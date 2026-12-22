module

public import Speissegger.Correspondence.Progression
public import DulacOmin.Theorems

/-!
# Speissegger's correspondence germs on the sphere

An analytic field is specified by its two velocity components near
each spherical point. The endpoints lie on the union of transverse
cells, represented here by definable gates. Each passage stays in
one specified cell between its two distinct regular end limits.
No analyticity, injectivity or definability of the passage function
is assumed. The outgoing coordinate is injective near the end.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Sphere

variable {X Y : Space → Space} {H J : Set Space} {x y z : Space}


def Correspondence (f : ℝ → ℝ) : Prop :=
  ∃ (X : Space → Space) (W : Set Space) (C : Set (Set Space)) (ξ η : ℝ → Space) (δ : ℝ),
    AnalyticField X ∧ Sections W C ∧ AnalyticAt ℝ ξ 0 ∧ AnalyticAt ℝ η 0 ∧ 0 < δ ∧
    InjOn η (Ioo 0 δ) ∧ Tendsto f (𝓝[>] 0) (𝓝[>] 0) ∧
    ∀ᶠ r in 𝓝[>] (0:ℝ), (ξ r,η (f r)) ∈ successors X W C

private theorem coordinate {g : ℝ → Space} (h : AnalyticAt ℝ g 0) :
    ∃ U ∈ 𝓝 (0:ℝ), DefMap sourceAtoms U g := by
  have ha : AnalyticOnNhd ℝ g {0} := by rintro _ rfl; exact h
  obtain ⟨U,hu,hs,_,hg⟩ := compact_analytic_graph (T := sourceAtoms) isCompact_singleton ha
  exact ⟨U,hu.mem_nhds (hs rfl),hg⟩

private theorem interval (d : ℝ) : Definable sourceAtoms (Ioo 0 d) :=
  ((DefMap.const (0:ℝ)).less DefMap.var).inter (DefMap.var.less (DefMap.const d))

theorem Correspondence.definable {f : ℝ → ℝ} (h : Correspondence f) :
    ∃ ε > 0, DefMap sourceAtoms (Ioo 0 ε) f := by
  obtain ⟨X,W,C,ξ,η,δ,hX,hC,hξ,hη,hδ,hinj,ht,hp⟩ := h
  obtain ⟨U,hU,hξ⟩ := coordinate hξ
  obtain ⟨Z,hZ,hη⟩ := coordinate hη
  let V := Ioo 0 δ ∩ Z
  have hv : V ∈ 𝓝[>] (0:ℝ) := inter_mem (Ioo_mem_nhdsGT hδ) (nhdsWithin_le_nhds hZ)
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ U ∧ f r ∈ V ∧ (ξ r,η (f r)) ∈ successors X W C :=
    inter_mem (nhdsWithin_le_nhds hU) (inter_mem (ht hv) hp)
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  let D := Ioo 0 ε ×ˢ V
  have hD : Definable sourceAtoms D := by
    let q := DefMap.var (T := sourceAtoms) (X := ℝ × ℝ)
    exact (q.fst.test (interval ε)).inter (q.snd.test ((interval δ).inter hη.domain))
  let p := DefMap.var.restrict hD (subset_univ _)
  let g := fun z : ℝ × ℝ => (ξ z.1,η z.2)
  have hg : DefMap sourceAtoms D g :=
    (hξ.comp p.fst (fun _ h => (he h.1).1)).pair (hη.comp p.snd (fun _ h => h.2.2))
  have hh : graphOn (Ioo 0 ε) f = D ∩ g ⁻¹' successors X W C := by
    ext ⟨r,u⟩
    constructor
    · rintro ⟨hr,hu⟩
      change f r = u at hu
      subst u
      exact ⟨⟨hr,(he hr).2.1⟩,(he hr).2.2⟩
    rintro ⟨⟨hr,hu⟩,hstep⟩
    exact ⟨hr,hinj (he hr).2.1.1 hu.1 (hC.unique hX (he hr).2.2 hstep)⟩
  refine ⟨ε,hε,?_⟩
  rw [DefMap,hh]
  exact hg.preimage (hC.successors hX)

/-- One expansion of the real analytic exponential field defines
all sphere progression maps and short correspondence germs. -/
theorem correspondence_maps :
    OMinimal sourceAtoms ∧ ExpandsRanExp sourceAtoms ∧
    (∀ (X : Space → Space), AnalyticField X →
      DefMap sourceAtoms globe X ∧
      (∀ n ∈ globe, DefMap sourceAtoms univ (chartField n X)) ∧
      ∀ W C, Sections W C → DefMap sourceAtoms univ (forward X W C)) ∧
    ∀ f : ℝ → ℝ, Correspondence f → ∃ ε > 0, DefMap sourceAtoms (Ioo 0 ε) f :=
  ⟨source_oMinimal,common_expansion.expands,
    fun _ h => ⟨h.definable,fun _ hn => h.chart_definable hn,fun _ _ hC => hC.progression h⟩,
    fun _ h => h.definable⟩

/-- All short germs can be named simultaneously in Mathlib's first-order
semantics, together with the restricted analytic functions. -/
theorem correspondence_language : Named.Simultaneous sourceAtoms {f | Correspondence f} :=
  Named.simultaneous common_expansion (fun _ h => Correspondence.definable h)

end Speissegger.Sphere
