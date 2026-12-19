module

public import PeriodKoszul.Operators
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section

/-!
# The Koszul cochain complex and the null homotopies of the generators
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Koszul

open scoped BigOperators

open Finset

variable {ι R M : Type*} [LinearOrder ι] [CommRing R] [AddCommGroup M] [Module R M]

def part (p : ι → R) (s : Finset ι) : Row ι M →ₗ[R] Row ι M := ∑ i ∈ s, p i • up R M i

theorem part_apply (p : ι → R) (s : Finset ι) (x : Row ι M) :
    part p s x = ∑ i ∈ s, p i • up R M i x := by simp [part]

theorem part_swap (p : ι → R) (s : Finset ι) {i : ι} (hi : i ∉ s) (x : Row ι M) :
    part p s (up R M i x) = -up R M i (part p s x) := by
  simp only [part_apply,map_sum,map_smul,← sum_neg_distrib]
  refine sum_congr rfl (fun j hj => ?_)
  rw [up_swap (ne_of_mem_of_not_mem hj hi),smul_neg]

theorem part_square (p : ι → R) (s : Finset ι) (x : Row ι M) :
    part p s (part p s x) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [part]
  | insert i s hi ih =>
    have he : part (M := M) p (insert i s) = p i • up R M i + part p s := by simp [part,hi]
    rw [he]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,up_up,ih,part_swap p s hi,
      smul_zero,smul_neg,zero_add,add_zero,neg_add_cancel]

variable [Fintype ι]

def delta (p : ι → R) : Row ι M →ₗ[R] Row ι M := part p univ

theorem square (p : ι → R) (x : Row ι M) : delta p (delta p x) = 0 :=
  part_square _ _ _

theorem delta_apply (p : ι → R) (x : Row ι M) (S : Finset ι) :
    delta p x S = ∑ i ∈ S, sign S i • (p i • x (S.erase i)) := by
  rw [delta,part_apply,Finset.sum_apply]
  simp only [Pi.smul_apply,up_apply,smul_ite,smul_zero,sum_ite_mem,univ_inter]
  exact sum_congr rfl (fun _ _ => smul_comm _ _ _)

theorem homotopy (p : ι → R) (x : Row ι M) (i : ι) :
    delta p (down R M i x) + down R M i (delta p x) = p i • x := by
  simp only [delta,part_apply,map_sum,map_smul,← sum_add_distrib,← smul_add]
  rw [sum_eq_single i]
  · rw [up_down]
  · intro j _ hj
    rw [up_down_swap hj,neg_add_cancel,smul_zero]
  · simp

theorem contract (p t : ι → R) (x : Row ι M)
    (h : ∀ S, (∑ i, t i * p i) • x S = x S) (hx : delta p x = 0) :
    delta p (∑ i, t i • down R M i x) = x := by
  have hd (i : ι) : delta p (down R M i x) = p i • x := by
    simpa only [hx,map_zero,add_zero] using homotopy p x i
  simp only [map_sum,map_smul,hd,smul_smul,← sum_smul]
  exact funext h

end SharpPeriods.Koszul
