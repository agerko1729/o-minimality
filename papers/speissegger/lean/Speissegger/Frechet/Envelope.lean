module

public import DulacOmin.Selection

@[expose] public section

/-!
# A strictly increasing graph between two sets of anchors

For two positive slopes λ ≤ M, the piecewise affine function
`t ↦ min (λ t) (M t)` gives the smallest permitted increments.
A family of its translates is feasible if each lower translate
lies below each upper anchor there. The supremum of these
translates is an increasing Lipschitz function.
-/

noncomputable section
open Set Filter Topology
namespace Speissegger.Frechet

abbrev Pair := ℝ × ℝ
abbrev I : Set ℝ := Icc 0 1
abbrev square : Set Pair := I ×ˢ I
def anchors : Set Pair := {(0,0),(1,1)}

def cone (l M : ℝ) (x : ℝ) (a : Pair) := a.2 + min (l*(x-a.1)) (M*(x-a.1))

theorem cone_bounds {l M x y : ℝ} (hle : l ≤ M) (h : x ≤ y) (a : Pair) :
    l*(y-x) ≤ cone l M y a - cone l M x a ∧
      cone l M y a - cone l M x a ≤ M*(y-x) := by
  have hh := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr h)
  dsimp only [cone]
  rcases le_total (l*(x-a.1)) (M*(x-a.1)) with h₀ | h₀ <;>
    rcases le_total (l*(y-a.1)) (M*(y-a.1)) with h₁ | h₁
  · rw [min_eq_left h₀,min_eq_left h₁]; constructor <;> linarith
  · rw [min_eq_left h₀,min_eq_right h₁]; constructor <;> linarith
  · rw [min_eq_right h₀,min_eq_left h₁]; constructor <;> linarith
  rw [min_eq_right h₀,min_eq_right h₁]; constructor <;> linarith

def Compatible (L U : Set Pair) (l M : ℝ) : Prop :=
  ∀ a ∈ L, ∀ b ∈ U, cone l M b.1 a ≤ b.2

def envelope (L : Set Pair) (l M x : ℝ) := sSup (cone l M x '' L)

structure Slopes (l M : ℝ) : Prop where
  positive : 0 < l
  small : l ≤ 1
  large : 1 ≤ M

theorem Slopes.le {l M : ℝ} (h : Slopes l M) : l ≤ M := h.small.trans h.large

variable {l M : ℝ} {L U : Set Pair}

structure Feasible (L U : Set Pair) (l M : ℝ) : Prop where
  lower : anchors ⊆ L
  upper : anchors ⊆ U
  slopes : Slopes l M
  compatible : Compatible L U l M

namespace Feasible
variable (h : Feasible L U l M)
include h

theorem nonempty (x : ℝ) : (cone l M x '' L).Nonempty :=
  ⟨_,(0,0),h.lower (by simp [anchors]),rfl⟩

theorem bounded {x : ℝ} (hx : x ∈ I) : BddAbove (cone l M x '' L) := by
  refine ⟨1,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  have h₀ := (cone_bounds h.slopes.le hx.2 a).1
  have h₁ := h.compatible a ha (1,1) (h.upper (by simp [anchors]))
  have hn := mul_nonneg h.slopes.positive.le (sub_nonneg.mpr hx.2)
  exact (sub_nonneg.mp (hn.trans h₀)).trans h₁

theorem above {a : Pair} (ha : a ∈ L) {x : ℝ} (hx : x ∈ I) :
    cone l M x a ≤ envelope L l M x :=
  le_csSup (h.bounded hx) (mem_image_of_mem _ ha)

theorem at_lower {a : Pair} (ha : a ∈ L) (hx : a.1 ∈ I) : a.2 ≤ envelope L l M a.1 := by
  simpa [cone] using h.above ha hx

theorem at_upper {a : Pair} (ha : a ∈ U) : envelope L l M a.1 ≤ a.2 := by
  refine csSup_le (h.nonempty _) ?_
  rintro _ ⟨b,hb,rfl⟩
  exact h.compatible b hb a ha

theorem at_anchor {a : Pair} (ha : a ∈ anchors) (hx : a.1 ∈ I) : envelope L l M a.1 = a.2 :=
  le_antisymm (h.at_upper (h.upper ha)) (h.at_lower (h.lower ha) hx)

theorem bounds {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y) :
    l*(y-x) ≤ envelope L l M y - envelope L l M x ∧
      envelope L l M y - envelope L l M x ≤ M*(y-x) := by
  have h₁ : envelope L l M x ≤ envelope L l M y - l*(y-x) := by
    refine csSup_le (h.nonempty _) ?_
    rintro _ ⟨a,ha,rfl⟩
    linarith [(cone_bounds h.slopes.le hxy a).1,h.above ha hy]
  have h₂ : envelope L l M y ≤ envelope L l M x + M*(y-x) := by
    refine csSup_le (h.nonempty _) ?_
    rintro _ ⟨a,ha,rfl⟩
    linarith [(cone_bounds h.slopes.le hxy a).2,h.above ha hx]
  constructor <;> linarith

theorem increasing : StrictMonoOn (envelope L l M) I :=
  fun _ hx _ hy hxy => sub_pos.mp ((mul_pos h.slopes.positive (sub_pos.mpr hxy)).trans_le
    (h.bounds hx hy hxy.le).1)

theorem continuous : ContinuousOn (envelope L l M) I := by
  have hM : 0 ≤ M := zero_le_one.trans h.slopes.large
  have ht : LipschitzOnWith ⟨M,hM⟩ (envelope L l M) I := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change |envelope L l M x - envelope L l M y| ≤ M * |x-y|
    rcases le_total x y with hh | hh
    · rw [abs_of_nonpos (sub_nonpos.mpr hh),
        abs_of_nonpos (sub_nonpos.mpr (h.increasing.monotoneOn hx hy hh)),neg_sub,neg_sub]
      exact (h.bounds hx hy hh).2
    rw [abs_of_nonneg (sub_nonneg.mpr hh),
      abs_of_nonneg (sub_nonneg.mpr (h.increasing.monotoneOn hy hx hh))]
    exact (h.bounds hy hx hh).2
  exact ht.continuousOn

end Feasible
end Speissegger.Frechet
