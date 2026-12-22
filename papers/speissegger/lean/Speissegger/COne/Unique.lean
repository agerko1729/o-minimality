module

public import Speissegger.COne.Basic
public import DulacOmin.ReturnBounds

@[expose] public section

/-!
# Uniqueness along regular trajectories

Adapted from Dulac.Flow.GermAlong and DulacOmin.ReturnUniqueness.
Only the two arc images must lie in the C¹ locus.
-/

noncomputable section
open Set Filter Topology Dulac DulacOmin.Returns

namespace Speissegger.COne

set_option autoImplicit false

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {f g : ℝ → E} {a b : ℝ}

def Solution (X : E → E) (f : ℝ → E) (t : ℝ) :=
  HasDerivAt f (X (f t)) t ∧ ContDiffAt ℝ 1 X (f t)

theorem Solution.unique (hf : ∀ t ∈ Icc a b, Solution X f t)
    (hg : ∀ t ∈ Icc a b, Solution X g t) (h : f a = g a) : EqOn f g (Icc a b) := by
  have cf : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).1.continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).1.continuousAt.continuousWithinAt
  let S := f '' Icc a b ∪ g '' Icc a b
  have hs : IsCompact S := (isCompact_Icc.image_of_continuousOn cf).union (isCompact_Icc.image_of_continuousOn cg)
  have hd : ∀ x ∈ S, ContDiffAt ℝ 1 X x := by
    rintro x (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
    · exact (hf t ht).2
    exact (hg t ht).2
  obtain ⟨K,hK⟩ : ∃ K, LipschitzOnWith K X S := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
    intro x hx
    obtain ⟨k,U,hU,hk⟩ := (hd x hx).exists_lipschitzOnWith
    exact ⟨k,U,nhdsWithin_le_nhds hU,hk⟩
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ x => X x)
    (s := fun _ => S) (fun _ _ => hK) cf
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) cg
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) h

theorem Solution.uniqueOn {S : Set ℝ} (hS : S.OrdConnected)
    (hf : ∀ t ∈ S, Solution X f t) (hg : ∀ t ∈ S, Solution X g t) (ha : a ∈ S)
    (h : f a = g a) : EqOn f g S := by
  intro t ht
  rcases le_total a t with hl | hl
  · exact unique (fun _ hv => hf _ (hS.out ha ht hv)) (fun _ hv => hg _ (hS.out ha ht hv))
      h (right_mem_Icc.mpr hl)
  have hb {q : ℝ → E} (hq : ∀ v ∈ S, Solution X q v)
      (v : ℝ) (hv : v ∈ Icc (-a) (-t)) : Solution (-X) (fun u => q (-u)) v := by
    obtain ⟨hd,hq'⟩ := hq (-v) (hS.out ht ha ⟨le_neg.mp hv.2,neg_le.mp hv.1⟩)
    exact ⟨by simpa [Function.comp_def] using hd.scomp v (hasDerivAt_id' v).neg,hq'.neg⟩
  simpa using unique (hb hf) (hb hg) (by simpa using h) (right_mem_Icc.mpr (neg_le_neg hl))

end General

variable {X : Plane → Plane} {H W : Set Plane} {γ : ℝ → Plane} {t : ℝ}

theorem no_repeat (h : Segment X H γ 0 t) (ha : Regular X)
    (hw : γ 0 ∈ W) (hh : Disjoint H W) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ t) (he : γ u = γ v) : u = 0 ∧ v = t := by
  have hs (w : ℝ) (hw₁ : u ≤ w) (hw₂ : w ≤ t) (s : ℝ) (hs : s ∈ Icc 0 u) :
      Solution (-X) (fun z => γ (w-z)) s := by
    have hi : w-s ∈ Icc 0 t := ⟨sub_nonneg.mpr (hs.2.trans hw₁), (sub_le_self _ hs.1).trans hw₂⟩
    refine ⟨?_, (ha _ (h.regular _ hi)).neg⟩
    simpa [Function.comp_def] using (h.deriv _ hi).scomp s ((hasDerivAt_id' s).const_sub w)
  have h₀ := Solution.unique (hs u le_rfl (huv.le.trans hv)) (hs v huv.le hv)
    (by simpa using he) (right_mem_Icc.mpr hu)
  have hd : γ (v-u) = γ 0 := by simpa using h₀.symm
  have hn : ¬v-u < t := fun hl =>
    Set.disjoint_left.mp hh (h.inside (v-u) ⟨sub_pos.mpr huv,hl⟩) (hd.symm ▸ hw)
  constructor <;> linarith

theorem inj_open (h : Segment X H γ 0 t) (ha : Regular X)
    (hw : γ 0 ∈ W) (hh : Disjoint H W) : InjOn γ (Ioo 0 t) := by
  intro u hu v hv he
  rcases lt_trichotomy u v with hlt | he' | hgt
  · exact (hu.1.ne' (no_repeat h ha hw hh hu.1.le hlt hv.2.le he).1).elim
  · exact he'
  exact (hv.1.ne' (no_repeat h ha hw hh hv.1.le hgt hu.2.le he.symm).1).elim

theorem inj_closed (h : Segment X H γ 0 t) (ha : Regular X)
    (hw : γ 0 ∈ W) (hh : Disjoint H W) (hne : γ 0 ≠ γ t) : InjOn γ (Icc 0 t) := by
  have hi (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ t) (he : γ u = γ v) : False := by
    obtain ⟨rfl,rfl⟩ := no_repeat h ha hw hh hu huv hv he
    exact hne he
  intro u hu v hv he
  rcases lt_trichotomy u v with hlt | he' | hgt
  · exact (hi u v hu.1 hlt hv.2 he).elim
  · exact he'
  exact (hi v u hv.1 hgt hu.2 he.symm).elim

end Speissegger.COne
