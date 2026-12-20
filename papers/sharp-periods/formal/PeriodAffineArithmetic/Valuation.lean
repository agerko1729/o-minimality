module

public import PeriodAffineArithmetic.Coframe

@[expose] public section

/-!
# The matrix on any point over an algebraic function field
-/

namespace SharpPeriods.AffineArithmetic

open Set Function Filter AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Intrinsic derivatives and Euler pullbacks of affine equations
-/

section fRow

open AlgebraicGeometry
open scoped AlgebraicGeometry Schemes
open FreeConnection (space model fieldFrame coefficient standard sheaf)
open scoped Classical
variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
    {x : Fin n → A} {d : Fin n → Derivation ℂ A A}
variable (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))
variable [Smooth (space A).hom] {L : Type} [Field L] [Algebra ℂ L] (p : FieldPoint (space A) L)

theorem generator (δ : Derivation ℂ L L) (i : Fin r) :
    p.derivative (model D F) δ (fieldFrame p r i) =
      ∑ j, coefficient D F δ (Schemes.algebraMapOf p) i j • fieldFrame p r j := by
  rw [← (fieldFrame p r).sum_repr (p.derivative (model D F) δ (fieldFrame p r i))]
  simp only [FreeConnection.field_matrix]

theorem row (δ : Derivation ℂ L L) (w : Fin r → L) :
    p.derivative (model D F) δ ((fieldFrame p r).equivFun.symm w) =
      (fieldFrame p r).equivFun.symm (fun i => δ (w i) + ∑ j, w j * coefficient D F δ (Schemes.algebraMapOf p) j i) := by
  simp only [Module.Basis.equivFun_symm_apply,map_sum,p.leibniz (model D F) δ _ _,generator,
    Finset.smul_sum,smul_smul,Finset.sum_add_distrib,add_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra R L] [IsScalarTower ℂ R L] (T : CurveTest.Trait ℂ R L)

theorem euler : Nearby.Morphism (p.euler (model D F) T)
    (T.pull D.x (matrix D F) (Schemes.algebraMapOf p).toRingHom)
    ((fieldFrame p r).equivFun.restrictScalars R).toLinearMap := by
  let v := (fieldFrame p r).equivFun
  refine ⟨rfl,rfl,fun x => ?_⟩
  obtain ⟨w,rfl⟩ := v.symm.surjective x
  change v (p.derivative (model D F) _ (v.symm w)) = (T.pull _ _ _).op (v (v.symm w))
  rw [v.apply_symm_apply,row,v.apply_symm_apply]
  rfl

end fRow

/-!
## Valuative tests on an affine frame and its associated sheaf
-/

section fTest

open AlgebraicGeometry
open scoped AlgebraicGeometry Schemes
open FreeConnection (space model fieldFrame coefficient standard sheaf)
open scoped Classical
variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
    {x : Fin n → A} {d : Fin n → Derivation ℂ A A}
variable (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))
variable [Smooth (space A).hom] {L : Type} [Field L] [Algebra ℂ L] (p : FieldPoint (space A) L)

omit [Smooth (space A).hom] in
theorem map_spec (f : A →ₐ[ℂ] L) : Schemes.algebraMapOf (Schemes.specMap f) = f :=
  Schemes.spec_inj (Schemes.spec_recover _)

theorem singular_iff : RegularSingular (model D F) ↔ CurveTest.Stable D.x (matrix D F) := by
  constructor
  · intro h R K _ _ _ _ _ _ _ _ _ T f
    let p := Schemes.specMap f
    have he := (Valuation.stable_iff _ (euler D F p T)).mp (h R K T p)
    rwa [map_spec] at he
  intro h R K _ _ _ _ _ _ _ _ _ T p
  exact (Valuation.stable_iff _ (euler D F p T)).mpr (h R K T _)

theorem rational_iff : Rational (model D F) ↔ CurveTest.Test D.x (matrix D F) := by
  constructor
  · intro h R K _ _ _ _ _ _ _ _ _ T f
    let p := Schemes.specMap f
    have he := (Valuation.rational_iff _ (euler D F p T)).mp (h R K T p)
    rwa [map_spec] at he
  intro h R K _ _ _ _ _ _ _ _ _ T p
  exact (Valuation.rational_iff _ (euler D F p T)).mpr (h R K T _)

end fTest

/-!
## The matrix on any point over an algebraic function field
-/

section fPartialEq

open AlgebraicGeometry
open scoped AlgebraicGeometry Schemes
open FreeConnection (space model fieldFrame coefficient standard sheaf)
open scoped Classical
variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
    {x : Fin n → A} {d : Fin n → Derivation ℂ A A}
variable (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))
variable [Smooth (space A).hom] {L : Type} [Field L] [Algebra ℂ L] (p : FieldPoint (space A) L)
open Horizontal.Principal
variable {m d : ℕ} (T : SharpPeriods.Lattice.Calculus L (Fin m))
    (hz : FieldPoint.ComplexLinear T) (hc : Spread.Commuting T)

theorem partials (i j k) :
    (p.partials (model D F) T hz hc).matrix (fieldFrame p r).equivFun i j k =
      ∑ u, T.diff i (Schemes.algebraMapOf p (D.x u)) * Schemes.algebraMapOf p (matrix D F u j k) := by
  let v := fieldFrame p r
  change v.equivFun (p.derivative (model D F) _ (v.equivFun.symm (Pi.single j 1))) k = _
  have he : v.equivFun.symm (Pi.single j 1) = v j := by simp
  rw [he]
  exact FreeConnection.field_matrix D F p _ _ _

variable [Algebra (FunctionField m) L] (E : Descent.Basis (FunctionField m) L d)
    (he : Descent.Extends T ordinary)

include E he in
theorem specialize (Q : IntegralModels.Model (IntegralModels.row D.component (matrix D F))) :
    Mixed.Global (p.partials (model D F) T hz hc) := by
  let B := p.partials (model D F) T hz hc
  let v := (fieldFrame p r).equivFun
  let f := Schemes.algebraMapOf p
  have hm := ArithmeticOpen.maps (matrix D F) T (B.matrix v) f (coordinates D) hz (partials D F p T hz hc)
  exact ⟨_,v,ArithmeticOpen.arithmetic _ T _ _ E he B v Q hm⟩

theorem global (Q : IntegralModels.Model (IntegralModels.row D.component (matrix D F))) :
    WeylKatz.Bundle.Global (model D F) := by
  intro C s
  let V := C.generic s
  exact specialize D F (C.origin s) V.D _ _ V.frame V.extension_rule Q

end fPartialEq

end
end SharpPeriods.AffineArithmetic
