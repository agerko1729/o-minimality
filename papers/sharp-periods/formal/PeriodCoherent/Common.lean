module

public import PeriodCoherent.Cancellation
public import PeriodCoherent.Normal

@[expose] public section

/-!
# One bounded denominator suffices for all normalized polynomial cocycles
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul MvPolynomial

variable {ι A : Type*} [CommRing A] [LinearOrder ι] [Fintype ι] {j : ℕ} (d : Fin j → ℤ) (c : ℤ)

theorem common_stage (t : ℕ) (ht : ∀ a, d a - c ≤ t) (k : ℕ) (x : Row ι (Free ι A j))
    (hx : x ∈ (twist ι A d).numerators c k) (hn : Normal k univ x) :
    ∃ y ∈ (twist ι A d).numerators c t,
      decode _ (vars ι A) t y = decode _ (vars ι A) k x := by
  by_cases h : k ≤ t
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨_,(twist ι A d).advance_mem c hx u,decode_advance _ _ _ _⟩
  have hk : t ≤ k := le_of_not_ge h
  let y (S : Finset ι) (a : Fin j) := divide (exponent S (k-t)) (x S a)
  have hm (S : Finset ι) (a : Fin j) : x S a ∈ forms ι A (weightAt (c-d a) k S) := by
    rw [show weightAt (c-d a) k S = weightAt c k S - d a by unfold weightAt; omega]
    exact (mem_twist _ _ _).mp (hx S (Set.mem_univ S)) a
  have hy : y ∈ (twist ι A d).numerators c t := by
    refine ((twist ι A d).mem_num c t y).mpr fun S => (mem_twist _ _ _).mpr fun a => ?_
    have hv := divide_mem (exponent S (k-t)) (hm S a)
    rw [exponent_degree,show weightAt (c-d a) k S - (↑((k-t)*S.card):ℤ) = weightAt c t S - d a by
      unfold weightAt
      rw [Nat.cast_mul,Nat.cast_sub hk]
      ring] at hv
    exact hv
  have he : advance (vars ι A) (k-t) y = x := by
    funext S a
    exact cancel_full S k t (x S a) (c-d a) (hm S a) (by have := ht a; omega)
      (fun v hv i => hn S a v hv i (mem_univ i))
  refine ⟨y,hy,?_⟩
  simpa only [Nat.add_sub_of_le hk,he] using (decode_advance (vars ι A) t (k-t) y).symm

end SharpPeriods.Coherent
