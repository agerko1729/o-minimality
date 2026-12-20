module

public import PeriodFiniteHodge.Form

@[expose] public section

/-!
# The integral positive component pairing on dual zeroth homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Zero

open scoped BigOperators

open Module Function Set Hodge RationalHodge FiniteHodge
open scoped Classical ComplexOrder

variable {V I : Type} [AddCommGroup V] [Module ℂ V] (A : Basis I ℂ V)
  {L : Set (Dual ℂ V)} (h : Full L) (hi : ∀ a ∈ L, ∀ j, a (A j) ∈ ZC)

include hi in
theorem bar_value (a : Dual ℂ V) (j : I) :
    conjugate h a (A j) = star (a (A j)) := by
  let f : Anti (Dual ℂ V) ℂ := (Dual.eval ℂ V (A j)).comp (conjugate h)
  let g : Anti (Dual ℂ V) ℂ :=
    { toFun a := star (a (A j))
      map_add' _ _ := star_add _ _
      map_smul' _ _ := star_mul' _ _ }
  have he : f = g := by
    apply determines h
    intro x hx
    change conjugate h x (A j) = star (x (A j))
    rw [conjugate_mem h x hx]
    obtain ⟨z,hz⟩ := hi x hx j
    change (z:ℂ) = _ at hz
    rw [← hz,star_intCast]
  exact LinearMap.congr_fun he a

variable [Fintype I]

def dot : Bil (Dual ℂ V) where
  toFun a := {
    toFun b := ∑ j, a (A j) * b (A j)
    map_add' _ _ := by simp [mul_add,Finset.sum_add_distrib]
    map_smul' _ _ := by simp [mul_left_comm,Finset.mul_sum] }
  map_add' _ _ := LinearMap.ext fun _ => by simp [add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := LinearMap.ext fun _ => by simp [mul_assoc,Finset.mul_sum]

theorem dot_eq (a b : Dual ℂ V) : dot A a b = ∑ j, a (A j) * b (A j) := rfl

include hi in
theorem good : Positive h (dot A) where
  symmetric a b := by simp only [dot_eq,mul_comm]
  positive a ha := by
    have hn : ∃ j, a (A j) ≠ 0 := by
      by_contra! hz
      exact ha (A.ext hz)
    obtain ⟨j,hj⟩ := hn
    rw [dot_eq]
    simp_rw [bar_value A h hi]
    apply Finset.sum_pos'
    · intro k _
      exact mul_star_self_nonneg _
    exact ⟨j,Finset.mem_univ _,mul_star_self_pos (IsRegular.of_ne_zero hj)⟩
  integral a ha b hb := by
    rw [dot_eq]
    refine ZC.sum_mem fun i _ => ?_
    obtain ⟨u,hu⟩ := hi a ha i
    obtain ⟨v,hv⟩ := hi b hb i
    refine ⟨u*v,?_⟩
    exact (Int.cast_mul _ _).trans (congrArg₂ (· * ·) hu hv)

variable {W J : Type} [AddCommGroup W] [Module ℂ W] [Fintype J] (B : Basis J ℂ W)

theorem invariant (e : I ≃ J) (f : Dual ℂ V → Dual ℂ W)
    (he : ∀ a j, f a (B (e j)) = a (A j)) (a b : Dual ℂ V) : dot B (f a) (f b) = dot A a b := by
  rw [dot_eq,dot_eq,← e.sum_comp]
  simp only [he]

end SharpPeriods.RelativeBetti.Zero
