module

public import PeriodPureCurve.Laurent

@[expose] public section

/-! # The global sections of a Laurent twist on the projective line -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureCurve
open DeRham

open Polynomial LaurentPolynomial

abbrev Length (s : ℤ) := (s+1).toNat
abbrev Sections (s : ℤ) := Fin (Length s) → ℂ

def readLow (s : ℤ) : P →ₗ[ℂ] Sections s :=
  LinearMap.pi fun i => Polynomial.lcoeff ℂ i.val

def low (s : ℤ) : Sections s →ₗ[ℂ] P :=
  ∑ i : Fin (Length s), (monomial i.val).comp (LinearMap.proj i)

def high (s : ℤ) : Sections s →ₗ[ℂ] P :=
  ∑ i : Fin (Length s), (monomial (s-i.val).toNat).comp (LinearMap.proj i)

theorem low_eq (s) (z : Sections s) : low s z = ∑ i,monomial i.val (z i) := by
  rw [low,LinearMap.sum_apply]; rfl

theorem high_eq (s) (z : Sections s) : high s z = ∑ i,monomial (s-i.val).toNat (z i) := by
  rw [high,LinearMap.sum_apply]; rfl

theorem read_low (s) (z : Sections s) : readLow s (low s z) = z := by
  funext i
  change (low s z).coeff i.val = _
  rw [low_eq,Polynomial.finsetSum_coeff,Finset.sum_eq_single i]
  · rw [coeff_monomial,ite_eq_left rfl]
  · intro j _ h
    rw [coeff_monomial,ite_eq_right (fun e => h (Fin.ext e))]
  simp

theorem low_ends (s) (z : Sections s) (n : ℕ) (h : Length s ≤ n) : (low s z).coeff n = 0 := by
  rw [low_eq,Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_monomial,ite_eq_right (ne_of_lt (lt_of_lt_of_le i.isLt h))]

theorem match_sections (s) (z : Sections s) : incl (low s z) = T s * reverse (high s z) := by
  rw [low_eq,high_eq,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lower,upper,show s-((s-i.val).toNat:ℤ) = i.val by
    have h := i.isLt
    unfold Length at h
    omega]

theorem section_pair {s : ℤ} {x y : P} (h : incl x = T s * reverse y) :
    x = low s (readLow s x) ∧ y = high s (readLow s x) := by
  have e : x = low s (readLow s x) := by
    ext n
    by_cases t : n < Length s
    · exact (congrFun (read_low s (readLow s x)) ⟨n,t⟩).symm
    rw [low_ends _ _ _ (not_lt.mp t),←left_at x n,h,right,ite_eq_right (by unfold Length at t;omega)]
  refine ⟨e,twist_injective s ?_⟩
  exact h.symm.trans ((congrArg incl e).trans (match_sections s _))

theorem global {s : ℤ} {x y : P} : incl x = T s * reverse y ↔
    ∃! z : Sections s, x = low s z ∧ y = high s z := by
  constructor
  · intro h
    refine ⟨_,section_pair h,fun z e => ?_⟩
    rw [e.1,read_low]
  rintro ⟨z,⟨rfl,rfl⟩,_⟩
  exact match_sections s z

theorem constants {x y : P} (h : incl x = reverse y) : ∃ a : ℂ,x = Polynomial.C a ∧ y = Polynomial.C a := by
  have eq : incl x = T 0 * reverse y := by rw [T_zero,one_mul,h]
  have e : x = Polynomial.C (x.coeff 0) := by
    ext n
    by_cases t : n = 0
    · rw [t,Polynomial.coeff_C_zero]
    rw [←left_at x n,eq,right,ite_eq_right (by omega),Polynomial.coeff_C,ite_eq_right t]
  refine ⟨_,e,twist_injective 0 ?_⟩
  change T 0 * reverse y = T 0 * reverse _
  rw [←eq,T_zero,one_mul]
  nth_rw 1 [e]
  rw [incl,reverse,aeval_C,aeval_C]

end SharpPeriods.PureCurve
