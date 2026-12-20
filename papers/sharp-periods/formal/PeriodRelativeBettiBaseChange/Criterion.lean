module

public import PeriodRelativeBettiBaseChange.Ultra
public import PeriodSchemes.Pull
public import PeriodSchemes.Chart
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

@[expose] public section

/-!
# Using the scheme valuative criterion over a complex ultraproduct
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Schemes

namespace Ultra
variable {R : Type} [CommRing R] [Algebra ℂ R] [IsLocalRing R] {X S : Space}

theorem chart (p : affine R ⟶ X) : ∃ (C : Chart X) (f : C.ring →ₐ[ℂ] R), specMap f ≫ C.enter = p := by
  let x := p.left (IsLocalRing.closedPoint R)
  let C := Chart.above x
  have h : range p.left ⊆ range C.enter.left := by
    rintro _ ⟨y,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint y).map p.left.continuous).mem_open C.support_open (Chart.above_mem x)
  let u := IsOpenImmersion.lift C.enter.left p.left h
  have he : u ≫ C.enter.left = p.left := IsOpenImmersion.lift_fac _ _ _
  let f : affine R ⟶ affine C.ring := Over.homMk u (by rw [← C.enter.w,← Category.assoc,he,p.w])
  exact ⟨C,algebraMapOf f,by rw [spec_recover]; exact Over.OverMorphism.ext he⟩

variable {ι : Type} (U : Ultrafilter ι) (p : X ⟶ S) [UniversallyClosed p.left]

theorem existence (f : affine (K U) ⟶ X) (g : affine (V U) ⟶ S) (h : f ≫ p = specMap (inc U) ≫ g) :
    ∃ u : affine (V U) ⟶ X, specMap (inc U) ≫ u = f ∧ u ≫ p = g := by
  have hp : ValuativeCriterion.Existence p.left := by
    have e : UniversallyClosed p.left := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at e
    exact e.1
  let Q : ValuativeCommSq p.left := {
    R := V U
    K := K U
    i₁ := f.left
    i₂ := g.left
    commSq := ⟨congrArg Over.Hom.left h⟩ }
  let _ := hp Q
  have he : Q.commSq.lift ≫ p.left = g.left := Q.commSq.fac_right
  let u : affine (V U) ⟶ X := Over.homMk Q.commSq.lift (by rw [← p.w,← Category.assoc,he,g.w])
  exact ⟨u,Over.OverMorphism.ext Q.commSq.fac_left,Over.OverMorphism.ext he⟩

end Ultra

end SharpPeriods.RelativeBetti.BaseChange
