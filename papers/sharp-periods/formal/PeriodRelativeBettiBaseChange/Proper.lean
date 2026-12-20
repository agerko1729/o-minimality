module

public import PeriodRelativeBettiBaseChange.Character
public import PeriodRelativeBettiBaseChange.Standard

@[expose] public section

/-!
# Analytic properness of a universally closed morphism from a finite-type complex scheme
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open Filter Topology Set CategoryTheory AlgebraicGeometry Schemes
open scoped Topology Classical AffineRings Schemes Geometric
namespace Ultra

variable {ι : Type} (U : Ultrafilter ι) {X S : Space} [LocallyOfFiniteType X.hom]
  [CompactSpace X.left] (p : X ⟶ S) [UniversallyClosed p.left]

theorem lifting (x : ι → Point X) (y : Point S) (h : Tendsto (along p ∘ x) U (𝓝 y)) :
    ∃ z,Tendsto x U (𝓝 z) ∧ along p z = y := by
  let C := Chart.above (Schemes.origin y)
  have hy : y ∈ range C.map := by rw [Chart.image];exact Chart.above_mem _
  obtain ⟨w,hw⟩ := hy
  have hc : ∀ᶠ i in (U : Filter ι),along p (x i) ∈ range C.map :=
    h (C.embedding.isOpen_range.mem_nhds ⟨w,hw⟩)
  let v i := if e : along p (x i) ∈ range C.map then e.choose else w
  have eq : C.map ∘ v =ᶠ[(U : Filter ι)] along p ∘ x := hc.mono fun i hi => by
    simp only [Function.comp_apply,v,dite_eq_left hi]
    exact hi.choose_spec
  have hv : Tendsto v U (𝓝 w) := C.embedding.isInducing.tendsto_nhds_iff.mpr (hw.symm ▸ h.congr' eq.symm)
  let q := lift U (sample U v) (bounds U v hv)
  let bottom := specMap q ≫ C.enter
  obtain ⟨A,a,ha⟩ := in_chart U x
  let top := specMap (sample U a) ≫ A.enter
  have he : applyAt (A.enter ≫ p) ∘ a =ᶠ[(U : Filter ι)] C.map ∘ v := by
    filter_upwards [ha,eq] with i hi hj
    exact (Category.assoc _ _ _).symm.trans ((congrArg (along p) hi).trans hj.symm)
  have hf : top ≫ p = specMap (inc U) ≫ bottom := by
    unfold top bottom
    rw [Category.assoc,← Category.assoc (specMap (inc U)),← spec_comp,cast_lift]
    exact ascend U _ _ _ _ he
  obtain ⟨g,hg,hg'⟩ := existence U p _ _ hf
  obtain ⟨B,b,hb⟩ := chart g
  obtain ⟨r,hr⟩ := representatives U ((inc U).comp b)
  have heq : specMap (sample U r) ≫ B.enter = top := by rw [hr,spec_comp,Category.assoc,hb,hg]
  have he' := (descend U B.enter A.enter r a heq).trans ha
  let z := B.map ((standard U).comp b)
  refine ⟨z,((B.embedding.continuous.tendsto _).comp (evaluate U b r hr)).congr' he',?_⟩
  change (specMap ((standard U).comp b) ≫ B.enter) ≫ p = y
  rw [spec_comp,Category.assoc (specMap (standard U)) (specMap b),hb,Category.assoc,hg']
  unfold bottom
  rw [← Category.assoc,← spec_comp,evaluates U v hv]
  exact hw

theorem proper : IsProperMap (along p) := by
  refine isProperMap_iff_ultrafilter.mpr ⟨continuous_along _,fun U y hy => ?_⟩
  obtain ⟨x,hx,he⟩ := lifting U p id y hy
  exact ⟨x,he,hx⟩

end Ultra

end SharpPeriods.RelativeBetti.BaseChange
