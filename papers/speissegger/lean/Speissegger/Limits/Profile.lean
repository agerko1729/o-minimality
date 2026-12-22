module

public import Speissegger.Limits.Basic

@[expose] public section

/-!
# Samples of all intervals between finitely many values

Membership in a unary set is determined by a comparison
with its boundary values and a single sample in the
interval having the same comparisons.
-/

noncomputable section
open Set Filter Topology Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Limits

set_option autoImplicit false

variable {A E F : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {L : Set Atom}

variable {C : Set ℝ} {x y : ℝ} {ι : Type}

theorem interval_const (h : x ≤ y) (hgap : ∀ z ∈ Icc x y, z ∉ frontier C) : x ∈ C ↔ y ∈ C := by
  have hcov : Icc x y ⊆ interior C ∪ (closure C)ᶜ := by
    intro z hz
    by_cases he : z ∈ closure C
    · exact .inl (by_contra fun hn => hgap z hz ⟨he,hn⟩)
    exact .inr he
  have hd : Disjoint (interior C) (closure C)ᶜ :=
    Set.disjoint_left.mpr (fun _ hz hg => hg (subset_closure (interior_subset hz)))
  have hm (z) (hz : z ∈ Icc x y) (h : z ∈ C) : Icc x y ⊆ C := by
    have hi := (hcov hz).resolve_right (fun hg => hg (subset_closure h))
    exact (isPreconnected_Icc.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
      hd hcov ⟨z,hz,hi⟩).trans interior_subset
  exact ⟨fun h' => hm x (left_mem_Icc.mpr h) h' (right_mem_Icc.mpr h),
    fun h' => hm y (right_mem_Icc.mpr h) h' (left_mem_Icc.mpr h)⟩

def Same (f : ι → ℝ) (x y : ℝ) := ∀ j, (x < f j ↔ y < f j) ∧ (f j < x ↔ f j < y)

variable {f : ι → ℝ}

theorem Same.symm (h : Same f x y) : Same f y x := fun i => ⟨(h i).1.symm,(h i).2.symm⟩

theorem Same.membership (h : Same f x y) (hC : frontier C ⊆ range f) : x ∈ C ↔ y ∈ C := by
  have aux {x y : ℝ} (h : Same f x y) (hxy : x < y) : x ∈ C ↔ y ∈ C := by
    apply interval_const hxy.le
    intro z hz hc
    obtain ⟨i,rfl⟩ := hC hc
    rcases hz.1.eq_or_lt with he | hl
    · exact hz.1.not_gt ((h i).2.mpr (he ▸ hxy))
    exact hz.2.not_gt ((h i).1.mp hl)
  rcases lt_trichotomy x y with hl | rfl | hl
  · exact aux h hl
  · rfl
  exact (aux h.symm hl).symm

abbrev Label (ι : Type) := Option ι × Option ι

def pick (f : ι → ℝ) : Label ι → ℝ
  | (none,none) => 0
  | (some i,none) => f i+1
  | (none,some j) => f j-1
  | (some i,some j) => (1/2:ℝ)*(f i+f j)

theorem pick_definable {g : ι → A → ℝ} (hg : ∀ i, DefMap L univ (g i)) (j : Label ι) :
    DefMap L univ (fun a => pick (fun i => g i a) j) := by
  rcases j with ⟨_ | i,_ | j⟩
  · exact DefMap.const 0
  · exact (hg j).sub (DefMap.const 1)
  · exact (hg i).add (DefMap.const 1)
  exact (DefMap.const (1/2:ℝ)).smul ((hg i).add (hg j))

theorem same_of_separated (h : ∀ i, (f i < x ∧ f i < y) ∨ (x < f i ∧ y < f i)) : Same f x y := by
  intro i
  rcases h i with h | h
  · exact ⟨iff_of_false h.1.not_gt h.2.not_gt,iff_of_true h.1 h.2⟩
  exact ⟨iff_of_true h.1 h.2,iff_of_false h.1.not_gt h.2.not_gt⟩

theorem pick_exists [Finite ι] (f : ι → ℝ) (x : ℝ) : ∃ j, Same f x (pick f j) := by
  by_cases hx : x ∈ range f
  · obtain ⟨i,rfl⟩ := hx
    refine ⟨(some i,some i),?_⟩
    rw [show pick f (some i,some i) = f i by dsimp [pick]; ring]
    exact fun _ => ⟨.rfl,.rfl⟩
  have h (i : ι) : f i < x ∨ x < f i := lt_or_gt_of_ne (fun he => hx ⟨i,he⟩)
  by_cases ha : (range f ∩ Iio x).Nonempty
  · obtain ⟨_,⟨⟨i,rfl⟩,hi⟩,hmax⟩ := ((finite_range f).inter_of_left _).isCompact.exists_isMaxOn ha continuousOn_id
    by_cases hb : (range f ∩ Ioi x).Nonempty
    · obtain ⟨_,⟨⟨j,rfl⟩,hj⟩,hmin⟩ := ((finite_range f).inter_of_left _).isCompact.exists_isMinOn hb continuousOn_id
      have hij : f i < f j := hi.trans hj
      have h₀ : f i < pick f (some i,some j) := by dsimp [pick]; linarith
      have h₁ : pick f (some i,some j) < f j := by dsimp [pick]; linarith
      refine ⟨(some i,some j),same_of_separated fun k => ?_⟩
      rcases h k with hk | hk
      · exact .inl ⟨hk,(hmax ⟨mem_range_self _,hk⟩).trans_lt h₀⟩
      exact .inr ⟨hk,h₁.trans_le (hmin ⟨mem_range_self _,hk⟩)⟩
    refine ⟨(some i,none),same_of_separated fun k => ?_⟩
    have hk := (h k).resolve_right (fun hh => hb ⟨_,mem_range_self _,hh⟩)
    exact .inl ⟨hk,(hmax ⟨mem_range_self _,hk⟩).trans_lt (by dsimp [pick]; linarith)⟩
  have hk (i : ι) := (h i).resolve_left (fun hh => ha ⟨_,mem_range_self _,hh⟩)
  by_cases hb : (range f ∩ Ioi x).Nonempty
  · obtain ⟨_,⟨⟨j,rfl⟩,hj⟩,hmin⟩ := ((finite_range f).inter_of_left _).isCompact.exists_isMinOn hb continuousOn_id
    have h₁ : pick f (none,some j) < f j := by dsimp [pick]; linarith
    exact ⟨(none,some j),same_of_separated (fun i => .inr ⟨hk i,h₁.trans_le (hmin ⟨mem_range_self _,hk i⟩)⟩)⟩
  exact ⟨(none,none),fun i => (hb ⟨_,mem_range_self _,hk i⟩).elim⟩

theorem test_iff [Finite ι] (h : frontier C ⊆ range f) (x : ℝ) :
    x ∈ C ↔ ∃ j, pick f j ∈ C ∧ Same f x (pick f j) := by
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := pick_exists f x
    exact ⟨j,(hj.membership h).mp hx,hj⟩
  rintro ⟨j,hx,hj⟩
  exact (hj.membership h).mpr hx

end Speissegger.Limits
