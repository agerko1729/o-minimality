module

public import PeriodAlgebraicBundle.Pullback
public import PeriodCurveTest.Arc
public import PeriodNearby.Morphisms
public import PeriodCurveTest.Graph
public import PeriodAlgebraicBundle.Periods

@[expose] public section

/-! # The intrinsic Euler operator at an algebraic curve valuation -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle

open AlgebraicGeometry SharpPeriods.Lattice
open scoped AlgebraicGeometry

variable {L : Type} [Field L] [Algebra ℂ L]

def toDer (D : RingDerivative L) (h : ∀ c, D.op (algebraMap ℂ L c) = 0) : Derivation ℂ L L :=
  Derivation.mk' {
    toFun := D.op
    map_add' := map_add _
    map_smul' := by
      intro a b
      simp only [Algebra.smul_def,D.product,h,zero_mul,zero_add,RingHom.id_apply]
  } (fun a b => by
    change D.op (a*b) = a * D.op b + b * D.op a
    rw [D.product,mul_comm (D.op a),add_comm])

variable {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom]
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    {R : Type} [CommRing R] [Algebra ℂ R] [Algebra R L] [IsScalarTower ℂ R L]
    (p : FieldPoint X L) (F : Connection M) (T : CurveTest.Trait ℂ R L)

namespace FieldPoint

/-- The Euler derivative acts on the pullback of the actual module stalk. -/
def euler : EulerOp R (p.space M) where
  t := T.t
  constants := (algebraMap ℂ R).comp (Rat.castHom ℂ)
  op := p.derivative F (toDer T.diff T.scalar)
  linear a x := by
    rw [← IsScalarTower.algebraMap_smul L,p.leibniz F _ _ _, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply ℂ R L]
    rw [Derivation.map_algebraMap,zero_smul,zero_add,IsScalarTower.algebraMap_apply ℂ R L,IsScalarTower.algebraMap_smul]
  shift x := by
    rw [← IsScalarTower.algebraMap_smul L,p.leibniz F _ _ _]
    rw [show toDer T.diff T.scalar (algebraMap R L T.t) = algebraMap R L T.t from T.parameter]
    simp only [IsScalarTower.algebraMap_smul]

variable (C : Chart M) (h : p.center ∈ C.U.val)

def asRow := (p.basis C h).equivFun.restrictScalars R

theorem euler_map : Nearby.Morphism (p.euler F T) (T.pull C.t (C.matrix F) (p.onRing C.U h).toRingHom)
    (p.asRow (R := R) C h).toLinearMap := by
  refine ⟨rfl,rfl,fun x => ?_⟩
  let e := (p.basis C h).equivFun
  obtain ⟨w,rfl⟩ := e.symm.surjective x
  change e (p.derivative F _ (e.symm w)) = (T.pull _ _ _).op (e (e.symm w))
  rw [e.apply_symm_apply,p.row,e.apply_symm_apply]
  rfl

end FieldPoint
end SharpPeriods.AlgebraicBundle


end

/-! ## Curve regularity is independent of coordinates -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle

open AlgebraicGeometry SharpPeriods.Lattice
open scoped AlgebraicGeometry

namespace Valuation
variable {R P Q : Type*} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

def Stable (E : EulerOp R P) : Prop :=
  ∃ K : Submodule R P, K.FG ∧ Nearby.Full E.t K ∧ ∀ x ∈ K, E.op x ∈ K

variable {E : EulerOp R P} {D : EulerOp R Q} (e : P ≃ₗ[R] Q) (h : Nearby.Morphism E D e.toLinearMap)
include h

theorem inverse : Nearby.Morphism D E e.symm.toLinearMap := by
  refine ⟨h.t.symm,h.scalar.symm,fun x => e.injective ?_⟩
  change e (e.symm (D.op x)) = e (E.op (e.symm x))
  have hh : e (E.op (e.symm x)) = D.op (e (e.symm x)) := h.op (e.symm x)
  rw [hh,e.apply_symm_apply,e.apply_symm_apply]

theorem stable (a : Stable E) : Stable D := by
  obtain ⟨K,hk,hf,hs⟩ := a
  refine ⟨K.map e.toLinearMap,hk.map _,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨k,he⟩ := hf x
    exact ⟨k,_,he,by rw [map_smul,h.t];rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,hs _ hx,h.op _⟩

theorem stable_iff : Stable E ↔ Stable D := ⟨stable e h,stable e.symm (inverse e h)⟩
theorem rational_iff : Nearby.Regular E ↔ Nearby.Regular D :=
  ⟨h.quotient e.surjective,(inverse e h).quotient e.symm.surjective⟩

end Valuation

variable {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom]
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M)

/-- At every place of every algebraic curve mapping generically to the stratum,
the pullback has a full logarithmic lattice. The center may lie outside the stratum. -/
def RegularSingular : Prop :=
  ∀ (R L : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
    [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
    (T : CurveTest.Trait ℂ R L) (p : FieldPoint X L), Valuation.Stable (p.euler F T)

/-- The same condition with rational residual spectrum. -/
def Rational : Prop :=
  ∀ (R L : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
    [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
    (T : CurveTest.Trait ℂ R L) (p : FieldPoint X L), Nearby.Regular (p.euler F T)

theorem singular_iff : RegularSingular F ↔ ∀ C : Chart M, CurveTest.Stable C.t (C.matrix F) := by
  constructor
  · intro h C R L _ _ _ _ _ _ _ _ _ T f
    let p := FieldPoint.ofMap C.U f
    have he := Valuation.stable (p.asRow (R := R) C _) (p.euler_map F T C (FieldPoint.from_mem C.U f)) (h R L T p)
    rw [FieldPoint.on_from] at he
    exact he
  intro h R L _ _ _ _ _ _ _ _ _ T p
  obtain ⟨C,hx,_⟩ := shrink M ⊤ p.center (by trivial)
  exact (Valuation.stable_iff _ (p.euler_map F T C hx)).mpr (h C R L T (p.onRing C.U hx))

theorem rational_iff : Rational F ↔ ∀ C : Chart M, CurveTest.Test C.t (C.matrix F) := by
  constructor
  · intro h C R L _ _ _ _ _ _ _ _ _ T f
    let p := FieldPoint.ofMap C.U f
    have he := (Valuation.rational_iff _ (p.euler_map F T C (FieldPoint.from_mem C.U f))).mp (h R L T p)
    rw [FieldPoint.on_from] at he
    exact he
  intro h R L _ _ _ _ _ _ _ _ _ T p
  obtain ⟨C,hx,_⟩ := shrink M ⊤ p.center (by trivial)
  exact (Valuation.rational_iff _ (p.euler_map F T C hx)).mpr (h C R L T (p.onRing C.U hx))

theorem Rational.singular (h : Rational F) : RegularSingular F :=
  (singular_iff F).mpr fun C => ((rational_iff F).mp h C).stable

omit [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] in
theorem Chart.graphs (C : Chart M) (s : C.Pieces) (h : CurveTest.Test C.t (C.matrix F)) :
    Descent.GraphsOn (C.part s) (C.system F s).localMatrix 1 :=
  CurveTest.equation C.t (C.matrix F) (C.system F s) (C.generic s) (C.regular F s) (C.part_signs s)
    (C.into s) (into_axes C.Q rfl (C.generic s))
    (fun i j k => (evaluated C.Q rfl (C.generic s) (C.matrix F) i j k).symm) h

theorem Rational.frames (h : Rational F) : DefinableFrames F :=
  fun C s => C.graphs F s ((rational_iff F).mp h C)
end SharpPeriods.AlgebraicBundle
