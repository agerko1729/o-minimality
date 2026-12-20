module

public import PeriodAffineArithmetic.Theorem

@[expose] public section

/-!
# Stable and rational lattices of a pulled back system
-/

namespace SharpPeriods.ArithmeticPullback

open Set Function Filter AlgebraicBundle AffineArithmetic

set_option autoImplicit false

noncomputable section

/-!
## Pullback of the affine differential equation
-/

section pbPull

open scoped Classical Topology AlgebraicGeometry Schemes AffineArithmetic
open AlgebraicGeometry
open FreeConnection (space model standard fieldFrame)
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    {m n r : ℕ} (D : Coframe.Coordinates ℂ A (Fin m)) (F : FormalConnection.Flat A (Fin r → A))
    (f : A →ₐ[ℂ] B) (E : Coframe.Coordinates ℂ B (Fin n))

def pulled := FreeConnection.flat D F f (standard B r)

theorem copy (w : Fin r → A) (k : Fin r) : FreeConnection.copy f (standard B r) w k = f (w k) := by
  simpa only [standard,Pi.basisFun_repr] using FreeConnection.copy_repr f (standard B r) w k

theorem entry (i j k) :
    matrix E (pulled D F f) i j k =
      ∑ u, E.component i (f (D.x u)) * f (matrix D F u j k) := by
  change FreeConnection.act D F f (standard B r) (E.component i) (standard B r j) k = _
  rw [FreeConnection.gen]
  change (∑ u, _ • FreeConnection.copy f (standard B r) (F.apply (D.component u) (standard A r j))) k = _
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,copy]
  rfl

variable {L : Type} [CommRing L] [Algebra ℂ L] (g : B →ₐ[ℂ] L)
    (U : B → L) (hu : ∀ a, U a = ∑ i, U (E.x i) * g (E.component i a))

include hu in
theorem contraction (j k) :
    (∑ i, U (E.x i) * g (matrix E (pulled D F f) i j k)) =
      ∑ t, U (f (D.x t)) * g (f (matrix D F t j k)) := by
  simp only [entry,map_sum,map_mul,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => by rw [← Finset.sum_mul,← hu]

end pbPull

/-!
## Global nilpotence survives every morphism of smooth affine bases
-/

section pbField

open scoped Classical Topology AlgebraicGeometry Schemes AffineArithmetic
open AlgebraicGeometry
open FreeConnection (space model standard fieldFrame)
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    {m n r : ℕ} (D : Coframe.Coordinates ℂ A (Fin m)) (F : FormalConnection.Flat A (Fin r → A))
    (f : A →ₐ[ℂ] B) (E : Coframe.Coordinates ℂ B (Fin n))
open Horizontal.Principal
variable {L : Type} [Field L] {k : ℕ} (T : SharpPeriods.Lattice.Calculus L (Fin k))

theorem identical {M N : Type} [AddCommGroup M] [Module L M] [AddCommGroup N] [Module L N]
    {U : Descent.Connection T M} {V : Descent.Connection T N}
    {u : Descent.Basis L M r} {v : Descent.Basis L N r}
    (he : V.matrix v = U.matrix u) (h : U.Arithmetic u) : V.Arithmetic v := by
  obtain ⟨S,hS,hp⟩ := h
  refine ⟨S,hS,?_⟩
  filter_upwards [hp] with p hh hpr i
  obtain ⟨l,hl⟩ := hh hpr i
  refine ⟨l,fun a b => ?_⟩
  rw [V.eqn,he,Descent.vec,v.apply_symm_apply]
  simpa only [U.eqn,Descent.vec,u.apply_symm_apply] using hl a b

variable [Smooth (space A).hom] [Smooth (space B).hom] [Algebra ℂ L] (p : FieldPoint (space B) L)
    (hz : FieldPoint.ComplexLinear T) (hc : Spread.Commuting T)

def points (p : FieldPoint (space B) L) : FieldPoint (space A) L :=
  Schemes.specMap ((Schemes.algebraMapOf p).comp f)

theorem point_eq :
    (p.partials (model E (pulled D F f)) T hz hc).matrix (fieldFrame p r).equivFun =
      ((points f p).partials (model D F) T hz hc).matrix (fieldFrame (points f p) r).equivFun := by
  funext i j k
  rw [partials,partials,show Schemes.algebraMapOf (points f p) = _ from map_spec _]
  let g := Schemes.algebraMapOf p
  exact contraction D F f E g (fun a => T.diff i (g a))
    (Fields.decompose E.component (FieldPoint.vectorField T hz i) g (coordinates E)) j k

theorem global (h : WeylKatz.Bundle.Global (model D F)) :
    WeylKatz.Bundle.Global (model E (pulled D F f)) := by
  intro C s
  let Q := C.generic s
  let p := C.origin s
  let q := points f p
  let hs := constants C.Q Q
  have hg := ArithmeticOpen.Here.field _ q Q.frame Q.D Q.extension_rule hs Q.commutes
    (ArithmeticOpen.everywhere _ h _)
  refine ⟨_,(fieldFrame p r).equivFun,?_⟩
  exact identical Q.D (point_eq D F f E Q.D p hs Q.commutes)
    (hg.arithmetic Q.frame Q.extension_rule (fieldFrame q r).equivFun)

end pbField

/-!
## Stable and rational lattices of a pulled back system
-/

section pbVal

open scoped Classical Topology AlgebraicGeometry Schemes AffineArithmetic
open AlgebraicGeometry
open FreeConnection (space model standard fieldFrame)
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    {m n r : ℕ} (D : Coframe.Coordinates ℂ A (Fin m)) (F : FormalConnection.Flat A (Fin r → A))
    (f : A →ₐ[ℂ] B) (E : Coframe.Coordinates ℂ B (Fin n))
variable {R L : Type} [CommRing R] [Field L] [Algebra ℂ L] [Algebra R L]
    (T : CurveTest.Trait ℂ R L) (g : B →ₐ[ℂ] L)

theorem valuative : T.matrix E.x (matrix E (pulled D F f)) g.toRingHom =
    T.matrix D.x (matrix D F) (g.comp f).toRingHom := by
  funext j k
  exact contraction D F f E g (fun a => T.diff.op (g a))
    (Fields.decompose E.component (toDer T.diff T.scalar) g (coordinates E)) j k

variable [Smooth (space A).hom] [Smooth (space B).hom]
theorem singular (h : RegularSingular (model D F)) : RegularSingular (model E (pulled D F f)) := by
  apply (AffineArithmetic.singular_iff ..).mpr
  intro R L _ _ _ _ _ _ _ _ _ T g
  rw [CurveTest.Trait.pull,valuative]
  exact (AffineArithmetic.singular_iff ..).mp h R L T (g.comp f)

theorem rational (h : Rational (model D F)) : Rational (model E (pulled D F f)) := by
  apply (AffineArithmetic.rational_iff ..).mpr
  intro R L _ _ _ _ _ _ _ _ _ T g
  rw [CurveTest.Trait.pull,valuative]
  exact (AffineArithmetic.rational_iff ..).mp h R L T (g.comp f)

end pbVal

end
end SharpPeriods.ArithmeticPullback
