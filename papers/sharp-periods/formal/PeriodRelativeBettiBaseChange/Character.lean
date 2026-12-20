module

public import PeriodRelativeBettiBaseChange.Sample
public import PeriodRelativeBettiBaseChange.Criterion
public import PeriodRelativeBettiGeometric.Stratify

@[expose] public section

/-!
# Incidence of chart points in the ultraproduct agrees with eventual incidence
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open Filter Topology Set CategoryTheory AlgebraicGeometry Schemes
open scoped Topology Classical AffineRings Schemes Geometric
namespace Ultra

variable {ι : Type} (U : Ultrafilter ι)
variable {X S : Space} [LocallyOfFiniteType X.hom]

omit [LocallyOfFiniteType X.hom] in
theorem in_chart [CompactSpace X.left] (x : ι → Point X) :
    ∃ (C : Chart X) (p : ι → Char C.ring), C.map ∘ p =ᶠ[(U : Filter ι)] x := by
  obtain ⟨m,⟨D⟩⟩ := exists_cover X
  have h : ∀ᶠ i in (U : Filter ι), ∃ j,x i ∈ range (D.chart j).map :=
    .of_forall fun i => by
      obtain ⟨j,hj⟩ := D.covers (Schemes.origin (x i))
      exact ⟨j,by rw [Chart.image]; exact hj⟩
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp h
  obtain ⟨_,x₀,_⟩ := hj.exists
  let p i := if he : x i ∈ range (D.chart j).map then he.choose else x₀
  refine ⟨D.chart j,p,hj.mono fun i hi => ?_⟩
  simp only [Function.comp_apply,p,dite_eq_left hi]
  exact hi.choose_spec

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B]
    (p : affine A ⟶ S) (q : affine B ⟶ S)

local instance affine_lft : LocallyOfFiniteType (affine A).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom (algebraMap ℂ A))).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)

theorem descend (x : ι → Char A) (y : ι → Char B)
    (h : specMap (sample U x) ≫ p = specMap (sample U y) ≫ q) :
    applyAt p ∘ x =ᶠ[(U : Filter ι)] applyAt q ∘ y := by
  let a := specMap (sample U x)
  let b := specMap (sample U y)
  let f := join p q a b h
  obtain ⟨C,g,hg⟩ := chart f
  obtain ⟨z,hz⟩ := representatives U g
  let u := algebraMapOf (C.enter ≫ pr₁ p q)
  let v := algebraMapOf (C.enter ≫ pr₂ p q)
  have h₁ : sample U (fun i => (z i).comp u) = sample U x := spec_inj (by
    rw [Ultra.pre,hz,spec_comp,show specMap u = _ from spec_recover _,← Category.assoc,hg]
    exact join_fst _ _ _ _ _)
  have h₂ : sample U (fun i => (z i).comp v) = sample U y := spec_inj (by
    rw [Ultra.pre,hz,spec_comp,show specMap v = _ from spec_recover _,← Category.assoc,hg]
    exact join_snd _ _ _ _ _)
  filter_upwards [agrees U h₁,agrees U h₂] with i hi hj
  change specMap (x i) ≫ p = specMap (y i) ≫ q
  rw [← hi,← hj,spec_comp,spec_comp,show specMap u = _ from spec_recover _,show specMap v = _ from spec_recover _]
  simp only [Category.assoc,square]

omit [Algebra.FiniteType ℂ B] in
theorem ascend (x : ι → Char A) (y : ι → Char B) (h : applyAt p ∘ x =ᶠ[(U : Filter ι)] applyAt q ∘ y) :
    specMap (sample U x) ≫ p = specMap (sample U y) ≫ q := by
  obtain ⟨i₀,hi₀⟩ := h.exists
  let a i := specMap (x i)
  let b i := specMap (y i)
  let w i := if e : a i ≫ p = b i ≫ q then join p q (a i) (b i) e else join p q (a i₀) (b i₀) hi₀
  obtain ⟨C,z,hz⟩ := in_chart U w
  let u := algebraMapOf (C.enter ≫ pr₁ p q)
  let v := algebraMapOf (C.enter ≫ pr₂ p q)
  have eq : ∀ᶠ i in (U : Filter ι), (z i).comp u = x i ∧ (z i).comp v = y i := by
    filter_upwards [h,hz] with i hi hj
    change a i ≫ p = b i ≫ q at hi
    change specMap (z i) ≫ C.enter = w i at hj
    simp only [w,dite_eq_left hi] at hj
    constructor
    · apply spec_inj
      rw [spec_comp,show specMap u = _ from spec_recover _,← Category.assoc,hj,join_fst]
    apply spec_inj
    rw [spec_comp,show specMap v = _ from spec_recover _,← Category.assoc,hj,join_snd]
  have h₁ : (sample U z).comp u = sample U x := equal U (eq.mono fun _ he => he.1)
  have h₂ : (sample U z).comp v = sample U y := equal U (eq.mono fun _ he => he.2)
  rw [← h₁,← h₂,spec_comp,spec_comp,show specMap u = _ from spec_recover _,show specMap v = _ from spec_recover _]
  simp only [Category.assoc,square]

end Ultra

end SharpPeriods.RelativeBetti.BaseChange
