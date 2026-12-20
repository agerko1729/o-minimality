module

public import PeriodHodge.Integral
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

/-!
# The least common multiple of possible orders in a rational representation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Monodromy

open scoped BigOperators

open Polynomial
open scoped Classical

def orders (r : ℕ) : Finset ℕ := (Finset.Icc 1 (2*r)).filter fun d => d.totient ≤ r

/-- The lcm over all positive integers of totient at most `r` only
needs to inspect integers up to `2*r`. -/
def exponent (r : ℕ) := (orders r).lcm id

theorem exponent_dvd {r n : ℕ} (h : ∀ d : ℕ, 0 < d → d.totient ≤ r → d ∣ n) : exponent r ∣ n := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hd
  exact h d (Finset.mem_Icc.mp hu).1 hv

theorem factorial (r : ℕ) : exponent r ∣ (2*r).factorial := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨hu,hv⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
  exact Nat.dvd_factorial hu hv

theorem positive (r : ℕ) : 0 < exponent r := Nat.pos_of_dvd_of_pos (factorial r) (Nat.factorial_pos _)

theorem controls {r d : ℕ} (hd : 0 < d) (he : d.totient ≤ r) : d ∣ exponent r := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp h
  cases a with
  | zero => simp
  | succ a =>
    have ht : (p^(a+1)).totient ≤ r :=
      (Nat.le_of_dvd (Nat.totient_pos.mpr hd) (Nat.totient_dvd_of_dvd h)).trans he
    have ha : p ≤ 2*(p-1) := by have := hp.two_le; omega
    have hb : p^(a+1) ≤ 2*r := calc
      p^(a+1) = p^a * p := pow_succ _ _
      _ ≤ p^a * (2*(p-1)) := Nat.mul_le_mul_left _ ha
      _ = 2*(p^(a+1)).totient := by rw [Nat.totient_prime_pow_succ hp]; ring
      _ ≤ 2*r := Nat.mul_le_mul_left _ ht
    exact Finset.dvd_lcm (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pow_pos hp.pos _,hb⟩,ht⟩)

theorem order_bound {z : ℂ} {p : Polynomial ℤ} (hp : p.Monic) (hz : aeval z p = 0)
    (h : ∃ n : ℕ, n ≠ 0 ∧ z^n = 1) : 0 < orderOf z ∧ (orderOf z).totient ≤ p.natDegree := by
  obtain ⟨n,hn,he⟩ := h
  have ho := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one he) (Nat.pos_of_ne_zero hn)
  have hm := cyclotomic_eq_minpoly (IsPrimitiveRoot.orderOf z) ho
  have hd : (minpoly ℤ z).natDegree ≤ p.natDegree := natDegree_le_natDegree (minpoly.min ℤ z hp hz)
  exact ⟨ho,by simpa only [← hm,natDegree_cyclotomic] using hd⟩

theorem uniform_power {z : ℂ} {p : Polynomial ℤ} (hp : p.Monic) (hz : aeval z p = 0)
    (h : ∃ n : ℕ, n ≠ 0 ∧ z^n = 1) : z ^ exponent p.natDegree = 1 := by
  obtain ⟨ho,hd⟩ := order_bound hp hz h
  exact orderOf_dvd_iff_pow_eq_one.mp (controls ho hd)

end SharpPeriods.RelativeBetti.Monodromy
