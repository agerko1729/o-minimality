module

public import PeriodRelativeBettiMotion.Control

@[expose] public section

/-!
# Variable subdivisions of paths and their finite compositions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Motion

open Set Filter unitInterval
open scoped Topology Classical

variable {B : Type} [MetricSpace B] (A : B × I → Config) (k n : ℕ) (p : B × I)

def time : I :=
  ⟨min p.2.val (n * tick A k p.1),
    le_min p.2.2.1 (mul_nonneg n.cast_nonneg (tick_nonneg _ _ _)),(min_le_left _ _).trans p.2.2.2⟩

theorem continuous_time : Continuous (time A k n) :=
  ((continuous_subtype_val.comp continuous_snd).min
    (continuous_const.mul ((continuous_tick A k).comp continuous_fst))).subtype_mk _

@[simp] theorem time_zero : time A k 0 p = 0 := by
  apply Subtype.ext
  simp [time,p.2.2.1]

theorem time_finish (h : p.2.val ≤ n * tick A k p.1) : time A k n p = p.2 :=
  Subtype.ext (min_eq_left h)

theorem time_step : dist (time A k n p) (time A k (n+1) p) ≤ tick A k p.1 := by
  rw [Subtype.dist_eq,Real.dist_eq]
  change |min _ _ - min _ _| ≤ _
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  have ht := tick_nonneg A k p.1
  rw [abs_le]
  constructor <;> grind

def atTime := A (p.1,time A k n p)

def link := update (atTime A k n p) (atTime A k (n+1) p) (radius A k p.1)

def links (h : Tracks A) : Action (B × I) ℂ :=
  updates (h.comp (continuous_fst.prodMk (continuous_time A k n)))
    (h.comp (continuous_fst.prodMk (continuous_time A k (n+1)))) ((continuous_radius A k).comp continuous_fst)

def finiteMove (h : Tracks A) : ℕ → Action (B × I) ℂ
  | 0 => Action.id
  | j+1 => (finiteMove h j).trans (links A k j h)

variable (h : Tracks A)

theorem finite_next (z : ℂ) :
    (finiteMove A k h (n+1)).e p z = link A k n p ((finiteMove A k h n).e p z) := rfl

theorem stationary (he : time A k n p = time A k (n+1) p) :
    (finiteMove A k h (n+1)).e p = (finiteMove A k h n).e p := by
  refine Equiv.ext fun z => ?_
  rw [finite_next,link,atTime,atTime,he]
  exact shift_self _ _ _

theorem settled (he : p.2.val ≤ n * tick A k p.1) {m : ℕ} (hm : n ≤ m) :
    (finiteMove A k h m).e p = (finiteMove A k h n).e p := by
  have hs (l : ℕ) (hl : n ≤ l) : time A k l p = p.2 :=
    time_finish _ _ _ _ (he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (tick_nonneg _ _ _)))
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact (stationary A k m p h ((hs m hm).trans (hs _ (by omega)).symm)).trans ih

theorem finite_match (hc : ConstantCount A) (he : count A p.1 = k) (ht : 0 < tick A k p.1) :
    (A (p.1,0)).image ((finiteMove A k h n).e p) = atTime A k n p := by
  induction n with
  | zero => simp [finiteMove,Action.id,atTime]
  | succ n ih =>
    change Finset.image ((link A k n p) ∘ ((finiteMove A k h n).e p)) _ = _
    rw [← Finset.image_image,ih]
    exact tracks_step A k hc he ht (time_step A k n p)

end SharpPeriods.RelativeBetti.Motion
