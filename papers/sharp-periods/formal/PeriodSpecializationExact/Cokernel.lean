module

public import PeriodSpecializationSmooth.Theorem
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Grade one generates the cokernel on the entire differential module
-/

namespace SharpPeriods.SpecializationExact

open SharpPeriods.Lattice Nearby Specialization SpecializationSmooth Submodule Function

set_option autoImplicit false

noncomputable section

/-!
## Detecting generalized Euler eigenspaces in the quotient by a stable submodule
-/

section Euler

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {E : EulerOp R N}
  {P : Submodule R N} {a b : ℚ} {x : N}

theorem recover (hs : E.Stable P) (hn : b ≠ a) (hx : E.step b x ∈ P)
    (k : ℕ) (hk : (E.step a)^[k] x ∈ P) : x ∈ P := by
  induction k generalizing x with
  | zero => exact hk
  | succ k ih =>
    rw [iterate_succ_apply] at hk
    have hd : E.step b (E.step a x) ∈ P := by rw [E.step_comm]; exact step_stable hs _ hx
    have he := P.sub_mem (ih hd hk) hx
    rw [EulerOp.apply_step,EulerOp.apply_step,sub_sub_sub_cancel_left,← sub_smul,← map_sub] at he
    have hr := P.smul_mem (E.constants (b-a)⁻¹) he
    rwa [smul_smul,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hn),map_one,one_smul] at hr

theorem whole (d : Normal E) (x : N) : E.op x ∈ lower ⊤ E.t := by
  rw [d.euler]
  exact lower_mem _ _ mem_top

theorem shift_action (d : Normal E) (x : N) :
    E.step (-1) x = d.deriv (E.t • x) := by
  rw [d.bracket,EulerOp.apply_step,map_neg,map_one,neg_smul,one_smul,sub_neg_eq_add,d.euler,add_comm]

theorem torsion_lowers (d : Normal E) {k : ℕ} (hx : E.t^(k+1) • x = 0) :
    E.t^k • E.step (-1 - (k:ℚ)) x = 0 := by
  rw [← E.step_pow,sub_add_cancel,shift_action d,← mul_smul,← pow_succ',hx,map_zero]

end Euler

/-!
## Strictly higher steps of a rational filtration
-/

section Plus

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]

def plus (V : ℚ → Submodule R N) (h : Antitone V) (a : ℚ) : Submodule R N where
  carrier := {x | ∃ b : ℚ, a < b ∧ x ∈ V b}
  zero_mem' := ⟨_,lt_add_one _,Submodule.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨b,hb,hx⟩ ⟨c,hc,hy⟩
    exact ⟨min b c,lt_min hb hc,Submodule.add_mem _ (h (min_le_left _ _) hx) (h (min_le_right _ _) hy)⟩
  smul_mem' := by rintro c x ⟨b,hb,hx⟩; exact ⟨b,hb,Submodule.smul_mem _ c hx⟩

variable {E : EulerOp R N} (F : Filtered E)

abbrev upper := plus F.V F.decreasing

theorem plus_le (a : ℚ) : upper F a ≤ F.V a := by rintro _ ⟨b,hb,hx⟩; exact F.decreasing hb.le hx

theorem plus_stable (a : ℚ) : E.Stable (upper F a) := by
  rintro _ ⟨b,hb,hx⟩
  exact ⟨b,hb,F.stable b hx⟩

theorem plus_shift : upper F 1 = lower (upper F 0) E.t := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨b,hb,hx⟩
    rw [← sub_add_cancel b 1,F.toStrict.positive_shift (sub_pos.mpr hb)] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y,⟨_,sub_pos.mpr hb,hy⟩,rfl⟩
  · rintro _ ⟨y,⟨b,hb,hy⟩,rfl⟩
    exact ⟨_,lt_add_of_pos_left _ hb,F.shift b (lower_mem _ _ hy)⟩

theorem separate {a b : ℚ} {x : N} (hx : x ∈ F.V a) (hn : b ≠ a-1)
    (h : E.step b x ∈ upper F a) : x ∈ upper F a := by
  obtain ⟨k,c,hc,hk⟩ := F.nil a x hx
  exact recover (plus_stable F a) hn h k ⟨c,hc,hk⟩

end Plus

/-!
## Exhaustion on the discrete levels below one
-/

section Ladder

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
  {E : EulerOp R N} (F : Filtered E) (S : Steps F.V)

theorem level_antitone (m : ℕ) : Antitone (level m) :=
  fun _ _ h => sub_le_sub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)) _

theorem level_zero (m : ℕ) : level m 0 = 1 := by rw [level,Nat.cast_zero,zero_div,sub_zero]

theorem level_self {m : ℕ} (hm : 0 < m) : level m m = 0 := by
  rw [level,div_self (Nat.cast_ne_zero.mpr hm.ne'),sub_self]

theorem level_pos {m j : ℕ} (h : j < m) : 0 < level m j :=
  sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt h))).mpr (Nat.cast_lt.mpr h))

theorem level_neg {m j : ℕ} (hm : 0 < m) (h : m < j) : level m j < 0 :=
  sub_neg.mpr ((one_lt_div (Nat.cast_pos.mpr hm)).mpr (Nat.cast_lt.mpr h))

theorem reached (j : ℕ) (x : N) : ∃ k, x ∈ F.V (level S.m (j+k)) := by
  obtain ⟨a,ha⟩ := F.exhaustive x
  obtain ⟨k,hk⟩ := exists_nat_ge ((1-a)*S.m)
  have hb : level S.m k ≤ a :=
    sub_le_comm.mp ((le_div_iff₀ (Nat.cast_pos.mpr S.positive)).mpr hk)
  exact ⟨k,F.decreasing ((level_antitone _ (Nat.le_add_left k j)).trans hb) ha⟩

theorem ascend (j : ℕ) : upper F (level S.m (j+1)) ≤ F.V (level S.m j) := by
  rintro _ ⟨b,hb,hx⟩
  exact S.next j b hb hx

theorem positive {x : N} (hx : x ∈ upper F 0) : x ∈ F.V (level S.m (S.m-1)) := by
  apply ascend
  rwa [Nat.sub_add_cancel S.positive,level_self S.positive]

end Ladder

/-!
## Grade one generates the cokernel on the entire differential module
-/

section Surj

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {E : EulerOp R N}
  (F : Filtered E) (d : Normal E) (S : Steps F.V)

include d S in
theorem cokernel_span : F.V 1 ⊔ lower ⊤ E.t = ⊤ := by
  let P := F.V 1 ⊔ lower ⊤ E.t
  have he (x : N) : E.op x ∈ P := mem_sup_right (whole d x)
  have hs : E.Stable P := fun x _ => he x
  have ha (j : ℕ) : F.V (level S.m j) ≤ P := by
    induction j with
    | zero => rw [level_zero]; exact le_sup_left
    | succ j ih =>
      intro x hx
      obtain ⟨k,a,hk,hx'⟩ := F.nil _ x hx
      have hn := (level_succ S.positive j).1
      refine recover hs (sub_neg.mpr hn).ne' ?_ k (ih (S.next j a hk hx'))
      rw [EulerOp.apply_step,map_zero,zero_smul,sub_zero]
      exact he x
  apply top_unique
  intro x _
  obtain ⟨j,hj⟩ := reached F S 0 x
  exact ha _ hj

def Lowers : Prop := Set.MapsTo d.deriv (F.V 1) (F.V 0)

include S in
theorem preimage (hl : Lowers F d) {x : N} (hx : E.t • x ∈ F.V 1) : x ∈ F.V 0 := by
  have he : E.step (-1) x ∈ F.V 0 := by rw [shift_action d]; exact hl hx
  obtain ⟨j,hj⟩ := reached F S S.m x
  induction j with
  | zero => rwa [Nat.add_zero,level_self S.positive] at hj
  | succ j ih =>
    have hh : level S.m (S.m+j+1) < 0 := level_neg S.positive (by omega)
    rw [← Nat.add_assoc] at hj
    exact ih (ascend F S _ (separate F hj (by linarith only [hh]) ⟨0,hh,he⟩))

include S in
theorem cokernel_kernel (hl : Lowers F d) : F.V 1 ⊓ lower ⊤ E.t = lower (F.V 0) E.t := by
  refine le_antisymm ?_ (le_inf ?_ (map_mono le_top))
  · rintro _ ⟨hx,y,_,rfl⟩
    exact lower_mem _ _ (preimage F d S hl hx)
  · simpa only [zero_add] using F.shift 0

end Surj

end
end SharpPeriods.SpecializationExact
