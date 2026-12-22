module

public import Speissegger.Answer.Sphere
public import Speissegger.QuestionLeaves
public import Speissegger.COne.Unique

/-!
# A trajectory between distinct gates is embedded

Returning to an interior point would force an earlier visit to
the initial gate by backwards uniqueness. The closed segment
is then a continuous injection from a compact interval.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


variable {X : Space → Space} {H : Set Space} {γ : ℝ → Space} {t : ℝ}

lemma segment_inj (h : Sphere.Segment X H γ 0 t) (ha : AnalyticOnNhd ℝ X sphere)
    (hx : γ 0 ∉ H) (hne : γ 0 ≠ γ t) : InjOn γ (Icc 0 t) := by
  have hk (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ t) (he : γ u = γ v) : False := by
    have hs (w : ℝ) (hw₁ : u ≤ w) (hw₂ : w ≤ t) (s : ℝ) (hs : s ∈ Icc 0 u) :
        COne.Solution (-X) (fun z => γ (w-z)) s := by
      have hi : w-s ∈ Icc 0 t := ⟨sub_nonneg.mpr (hs.2.trans hw₁),(sub_le_self _ hs.1).trans hw₂⟩
      refine ⟨?_,(ha _ (h.surface hi)).neg.contDiffAt⟩
      simpa [Function.comp_def] using (h.deriv _ hi).scomp s ((hasDerivAt_id' s).const_sub w)
    have h₀ := COne.Solution.unique (hs u le_rfl (huv.le.trans hv)) (hs v huv.le hv)
      (by simpa using he) (right_mem_Icc.mpr hu)
    have hd : γ (v-u) = γ 0 := by simpa using h₀.symm
    rcases ((sub_le_self v hu).trans hv).eq_or_lt with hh | hh
    · exact hne (hd.symm.trans (congrArg γ hh))
    exact hx (hd ▸ h.inside (v-u) ⟨sub_pos.mpr huv,hh⟩)
  intro u hu v hv he
  rcases lt_trichotomy u v with h | h | h
  · exact (hk _ _ hu.1 h hv.2 he).elim
  · exact h
  exact (hk _ _ hv.1 h hu.2 he.symm).elim

theorem segment_embedding (h : Sphere.Segment X H γ 0 t) (ha : AnalyticField X)
    (hx : γ 0 ∉ H) (hne : γ 0 ≠ γ t) : IsEmbedding ((Ioo 0 t).domRestrict γ) := by
  obtain ⟨Y,he,hY⟩ := ha.intrinsic.extension
  have hi := segment_inj (h.agree he) hY hx hne
  have hc : ContinuousOn γ (Icc 0 t) :=
    fun _ h' => (h.deriv _ h').continuousAt.continuousWithinAt
  have he' : IsEmbedding ((Icc 0 t).domRestrict γ) :=
    (hc.domRestrict.isClosedEmbedding (fun x y h => Subtype.ext (hi x.property y.property h))).isEmbedding
  exact he'.comp (IsEmbedding.inclusion Ioo_subset_Icc_self)

end Speissegger.Question
