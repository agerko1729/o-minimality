module

public import PeriodEtale.Atlas

@[expose] public section

/-!
# The covering space associated to a local system
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter

open scoped Topology
variable {X V : Type} [TopologicalSpace X]

namespace Atlas
variable (S : Atlas X V) (i : X)

def chart : ↥(S.proj ⁻¹' S.U i) ≃ ↥(S.U i) × V where
  toFun z := (⟨z.val.point,z.prop⟩,(S.frame i z.val.point).symm z.val.value)
  invFun y := ⟨S.sect i y.2 y.1,y.1.prop⟩
  left_inv z := Subtype.ext (Total.ext rfl ((S.frame i z.val.point).apply_symm_apply z.val.value))
  right_inv y := Prod.ext (Subtype.ext rfl) ((S.frame i y.1.val).symm_apply_apply y.2)

theorem chart_cont [TopologicalSpace V] : Continuous (S.chart i) := by
  have hp : Continuous (fun z : ↥(S.proj ⁻¹' S.U i) => z.val.point) :=
    S.continuous_proj.comp continuous_subtype_val
  have hq : Continuous (fun z : ↥(S.proj ⁻¹' S.U i) =>
      (S.frame i z.val.point).symm z.val.value) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    let c := (S.frame i z.val.point).symm z.val.value
    have hm : z.val ∈ S.sheet i c := ⟨z.prop,((S.frame i _).apply_symm_apply _).symm⟩
    have he : ∀ᶠ y : ↥(S.proj ⁻¹' S.U i) in 𝓝 z, y.val ∈ S.sheet i c :=
      continuous_subtype_val.continuousAt ((S.open_sheet i c).mem_nhds hm)
    exact (continuousAt_const (y := c)).congr_of_eventuallyEq (he.mono fun y hy =>
      (S.frame i y.val.point).symm_apply_eq.mpr hy.2)
  have hp' : Continuous (fun z : ↥(S.proj ⁻¹' S.U i) => (⟨z.val.point,z.prop⟩ : S.U i)) :=
    hp.subtype_mk _
  exact hp'.prodMk hq

theorem unchart_cont [TopologicalSpace V] [DiscreteTopology V] : Continuous (S.chart i).symm := by
  have hc : Continuous (fun y : ↥(S.U i) × V => S.sect i y.2 y.1) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hp : Continuous (fun z : ↥(S.U i) × V => z.1.val) :=
      continuous_subtype_val.comp continuous_fst
    refine ((S.continuous_sect i y.2 y.1.prop).comp (f := fun z : ↥(S.U i) × V => z.1.val) (x := y)
      hp.continuousAt).congr_of_eventuallyEq ?_
    have hh : ∀ᶠ z : ↥(S.U i) × V in 𝓝 y, z.2 = y.2 :=
      continuous_snd.continuousAt ((isOpen_discrete {y.2}).mem_nhds (mem_singleton _))
    exact hh.mono (fun z hz => congrArg (fun c => S.sect i c z.1) hz)
  exact hc.subtype_mk (fun y => y.1.prop)

theorem covering : IsCoveringMap S.proj := by
  let : TopologicalSpace V := ⊥
  let : DiscreteTopology V := ⟨rfl⟩
  intro t
  have h : IsEvenlyCovered S.proj t V := by
    refine ⟨inferInstance,S.U t,S.center t,S.isOpen t,(S.isOpen t).preimage S.continuous_proj,?_,?_⟩
    · exact ⟨S.chart t,S.chart_cont t,S.unchart_cont t⟩
    · exact fun _ => rfl
  exact h.to_isEvenlyCovered_preimage

end Atlas

end SharpPeriods.Etale
