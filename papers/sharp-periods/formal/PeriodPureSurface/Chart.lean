module

public import PeriodPureSurface.Plane

@[expose] public section

/-! # Smooth scalar weights under analytic coordinate changes. -/

noncomputable section

open Set Function Filter Complex MeasureTheory
open scoped Classical Topology ContDiff
namespace SharpPeriods.PureSurface

variable {X J : Type} [TopologicalSpace X]

abbrev Chart (X : Type) [TopologicalSpace X] := OpenPartialHomeomorph ℂ X
abbrev trans (u v : Chart X) := u.trans v.symm
abbrev domain (u v : Chart X) := (trans u v).source

theorem domain_iff (u v : Chart X) {z : ℂ} :
    z∈domain u v ↔ z∈u.source ∧ u z∈v.target := Iff.rfl

theorem target (u v : Chart X) : (trans u v).target=domain v u := rfl

theorem next {u v : Chart X} {z : ℂ} (p : z∈domain u v) :
    trans u v z ∈ v.source := v.map_target p.2

theorem same {u v : Chart X} {z : ℂ} (p : z∈domain u v) : v (trans u v z) = u z := v.right_inv p.2

theorem near {Y : Type} {u v : Chart X} {z : ℂ} (p : z∈domain u v) (f : X → Y) :
    f ∘ u =ᶠ[𝓝 z] (f ∘ v) ∘ trans u v := by
  filter_upwards [(trans u v).open_source.mem_nhds p] with w hw
  exact congrArg f (same hw).symm

def Conformal (c : J → Chart X) := ∀i j z,z∈domain (c i) (c j) → AnalyticAt ℂ (trans (c i) (c j)) z

def Local (u : Chart X) (f : X → ℝ) := ∀z∈u.source,ContDiffAt ℝ 2 (f ∘ u) z

theorem transition {u v : Chart X} {f : X → ℝ} {z : ℂ} (h : z∈domain u v)
    (t : AnalyticAt ℂ (trans u v) z) (p : Local v f) :
    ContDiffAt ℝ 2 (f ∘ u) z ∧
    fderiv ℝ (f ∘ u) z = (fderiv ℝ (f ∘ v) (trans u v z)).comp (fderiv ℝ (trans u v) z) := by
  have a := p _ (next h)
  have b := (t.contDiffAt (n:=2)).restrict_scalars ℝ
  have e := near h f
  exact ⟨(a.comp z b).congr_of_eventuallyEq e,e.fderiv_eq.trans
    (fderiv_comp _ (a.differentiableAt (by norm_num)) (b.differentiableAt (by norm_num)))⟩

def cut (u : Chart X) (f : X → ℝ) := u.source.indicator (f ∘ u)

theorem cut_near (u : Chart X) (f : X → ℝ) {z : ℂ} (hz : z∈u.source) :
    cut u f =ᶠ[𝓝 z] f ∘ u := by
  filter_upwards [u.open_source.mem_nhds hz] with w hw
  exact indicator_of_mem hw _

theorem cut_support (u : Chart X) (f : X → ℝ) (k : HasCompactSupport f)
    (s : tsupport f ⊆ u.target) :
    HasCompactSupport (cut u f) ∧ tsupport (cut u f) ⊆ u.source := by
  let K := u.symm '' tsupport f
  have hK : IsCompact K := k.image_of_continuousOn (u.symm.continuousOn.mono s)
  have p : support (cut u f) ⊆ K := by
    intro z hz
    have e : z∈u.source := by by_contra he; exact hz (indicator_of_notMem he _)
    have b : f (u z) ≠ 0 := fun h => hz ((cut_near u f e).self_of_nhds.trans h)
    exact ⟨_,subset_tsupport _ b,u.left_inv e⟩
  exact ⟨HasCompactSupport.of_support_subset_isCompact hK p,
    (closure_minimal p hK.isClosed).trans (image_subset_iff.mpr fun _ h => u.map_target (s h))⟩

theorem cut_smooth {u : Chart X} {f : X → ℝ} (p : Local u f) (s : tsupport (cut u f) ⊆ u.source) :
    ContDiff ℝ 2 (cut u f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases h : x∈u.source
  · exact (p x h).congr_of_eventuallyEq (cut_near u f h)
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp (mt (s ·) h))

end SharpPeriods.PureSurface
