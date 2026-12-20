module

public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-! # An integral formula for powers under a shear -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleShear

namespace Conjugate

variable {R : Type} [Ring R] (D Y U : R)

def coefficient : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 => D * coefficient n 0
  | n+1, k+1 => D * coefficient n (k+1) + Y * coefficient n k

theorem first (n : ℕ) : coefficient D Y n 0 = D^n := by
  induction n <;> simp [coefficient,pow_succ', *]

theorem off (n k : ℕ) (h : n < k) : coefficient D Y n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [coefficient]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [coefficient,ih (k+1) (by omega),ih k (by omega),mul_zero,mul_zero,add_zero]

theorem last (n : ℕ) : coefficient D Y n n = Y^n := by
  induction n with
  | zero => simp [coefficient]
  | succ n ih => rw [coefficient,off _ _ n (n+1) (by omega),mul_zero,zero_add,ih,pow_succ']

theorem total (n : ℕ) : ∑ k ∈ Finset.range (n+1), coefficient D Y n k = (D+Y)^n := by
  induction n with
  | zero => simp [coefficient]
  | succ n ih =>
    rw [Finset.sum_range_succ',pow_succ',add_mul,← ih]
    simp only [coefficient,Finset.sum_add_distrib,← Finset.mul_sum]
    have hh : (∑ k ∈ Finset.range (n+1), coefficient D Y n (k+1)) + coefficient D Y n 0 =
        ∑ k ∈ Finset.range (n+1), coefficient D Y n k := by
      rw [← Finset.sum_range_succ',Finset.sum_range_succ,off _ _ n (n+1) (by omega),add_zero]
    rw [add_right_comm,← mul_add,hh]

def bracket (T U : R) := T*U-U*T

theorem bracket_add (T V : R) : bracket (T+V) U = bracket T U + bracket V U := by
  unfold bracket
  noncomm_ring

theorem bracket_mul (T V : R) : bracket (T*V) U = T * bracket V U + bracket T U * V := by
  unfold bracket
  noncomm_ring

theorem recurrence (h : bracket D U = Y) (hY : Commute Y U) (n k : ℕ) :
    bracket (coefficient D Y n k) U = (k+1) • coefficient D Y n (k+1) := by
  have hy : bracket Y U = 0 := sub_eq_zero.mpr hY.eq
  induction n generalizing k with
  | zero => cases k <;> simp [coefficient,bracket]
  | succ n ih =>
    cases k with
    | zero => rw [coefficient,bracket_mul,ih,h,coefficient]; simp
    | succ k =>
      rw [coefficient,bracket_add,bracket_mul,bracket_mul,ih,ih,h,hy,coefficient]
      simp only [zero_mul,add_zero,smul_add,mul_smul_comm]
      simp only [succ_nsmul]
      abel

end Conjugate

end SharpPeriods.AlgebraicBundleShear


end

/-! ## Prime powers of the transformed operators -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleShear

namespace Conjugate

variable {R : Type} [Ring R] {p : ℕ} (hp : p.Prime) (hr : (p:R) = 0)

include hp hr in
theorem cancel {k : ℕ} (hk : 0 < k) (hk' : k < p) {x : R} (hz : k • x = 0) : x = 0 := by
  have hp' : p • x = 0 := by rw [nsmul_eq_mul,hr,zero_mul]
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hk')
  obtain ⟨a,b,h⟩ := hc.isCoprime
  calc
    x = (1 : ℤ) • x := (one_smul _ _).symm
    _ = (a*(p:ℤ)+b*(k:ℤ)) • x := by rw [h]
    _ = 0 := by rw [add_smul,mul_smul,mul_smul,natCast_zsmul,natCast_zsmul,hp',hz,smul_zero,smul_zero,add_zero]

include hp hr in
/-- If the second commutator vanishes and the old prime power commutes
with the potential, the two prime powers add. -/
theorem power (D Y U : R) (h : bracket D U = Y) (hY : Commute Y U) (hD : Commute (D^p) U) :
    (D+Y)^p = D^p + Y^p := by
  have hh (k : ℕ) (hk : k < p) : k ≠ 0 → coefficient D Y p k = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro _
      apply cancel hp hr (by omega) hk
      rw [← recurrence D Y U h hY]
      rcases eq_or_ne k 0 with rfl|hne
      · rw [first]; exact sub_eq_zero.mpr hD.eq
      · rw [ih (by omega) hne]; simp [bracket]
  rw [← total,Finset.sum_range_succ,last]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp.pos)
    (fun k hk hne => hh k (Finset.mem_range.mp hk) hne),first]

end Conjugate

end SharpPeriods.AlgebraicBundleShear
