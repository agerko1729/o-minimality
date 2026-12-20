module

public import PeriodRelativeBettiStrata.Tests
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section

/-!
# A finite choice of directions transverse to every highest homogeneous part
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set MvPolynomial
open scoped Classical

abbrev Space (m : ℕ) := Fin m → ℂ
abbrev Poly (m : ℕ) := MvPolynomial (Fin m) ℂ

theorem finite_tests {V ι : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (f : ι → V →ₗ[ℂ] ℂ) :
    ∃ s : Finset ι, ∀ x, (∀ i ∈ s, f i x = 0) → ∀ i, f i x = 0 := by
  let cut (s : Finset ι) := s.inf (fun i => (f i).ker)
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := wellFounded_lt.has_min (range cut) ⟨_,∅,rfl⟩
  refine ⟨s,fun x hx i => ?_⟩
  have he : (f i).ker ⊓ cut s = cut s := by
    by_contra hn
    have hh := hs (cut (insert i s)) (mem_range_self _)
    apply hh
    rw [show cut (insert i s) = (f i).ker ⊓ cut s from Finset.inf_insert]
    exact lt_of_le_of_ne inf_le_right hn
  have hg : cut s ≤ (f i).ker := he ▸ inf_le_left
  apply hg
  unfold cut
  rw [Finset.inf_eq_iInf]
  simp only [Submodule.mem_iInf]
  exact hx

/-- Evaluation at finitely many directions detects every nonzero
polynomial of the given bounded degree. -/
theorem sample (m d : ℕ) : ∃ s : Finset (Space m), ∀ p : Poly m, p.totalDegree ≤ d → p ≠ 0 →
    ∃ v ∈ s, MvPolynomial.eval v p ≠ 0 := by
  let M := restrictTotalDegree (Fin m) ℂ d
  let L (v : Space m) := (aeval v : Poly m →ₐ[ℂ] ℂ).toLinearMap.comp M.subtype
  obtain ⟨s,hs⟩ := finite_tests L
  refine ⟨s,fun p hp hn => by_contra fun he => ?_⟩
  push Not at he
  have e := hs ⟨p,(mem_restrictTotalDegree _ _ _).mpr hp⟩ he
  exact hn (MvPolynomial.funext (fun v => (e v).trans (map_zero _).symm))

variable {m : ℕ}

def topPart (p : Poly m) := homogeneousComponent p.totalDegree p

theorem top_degree (p : Poly m) : (topPart p).totalDegree ≤ p.totalDegree :=
  (homogeneousComponent_isHomogeneous _ _).totalDegree_le

theorem top_nonzero {p : Poly m} (h : p ≠ 0) : topPart p ≠ 0 := by
  obtain ⟨i,hi,he⟩ := p.support.exists_mem_eq_sup (support_nonempty.mpr h) (fun d => d.sum fun _ e => e)
  have hh : p.totalDegree = i.degree := he
  intro hz
  have he := congrArg (fun q : Poly m => q.coeff i) hz
  simp [topPart,coeff_homogeneousComponent,hh] at he
  exact (mem_support_iff.mp hi) he

theorem directions {ι : Type} (s : Finset ι) (d : ι → ℕ) :
    ∃ t : Finset (Space (m+1)), ∀ p : ι → Poly (m+1), (∀ i ∈ s, (p i).totalDegree ≤ d i) →
      ∃ v ∈ t, v 0 ≠ 0 ∧ ∀ i ∈ s, p i ≠ 0 → MvPolynomial.eval v (topPart (p i)) ≠ 0 := by
  obtain ⟨t,ht⟩ := sample (m+1) (1 + ∑ i ∈ s, d i)
  refine ⟨t,fun p hp => ?_⟩
  let q (i : ι) := if p i = 0 then 1 else topPart (p i)
  have hn (i) : q i ≠ 0 := by unfold q;split <;> simp_all [top_nonzero]
  have hd (i) (hi : i ∈ s) : (q i).totalDegree ≤ d i := by
    unfold q
    split
    · simp
    · exact (top_degree _).trans (hp i hi)
  let Q := X (0 : Fin (m+1)) * ∏ i ∈ s, q i
  have hQ : Q.totalDegree ≤ 1 + ∑ i ∈ s, d i :=
    (totalDegree_mul _ _).trans (Nat.add_le_add (by simp)
      ((totalDegree_finsetProd _ _).trans (Finset.sum_le_sum hd)))
  obtain ⟨v,hv,hz⟩ := ht Q hQ (mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)))
  simp only [Q,map_mul,eval_X,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at hz
  exact ⟨v,hv,hz.1,fun i hi he => by simpa [q,he] using hz.2 i hi⟩

end SharpPeriods.RelativeBetti.Strata
