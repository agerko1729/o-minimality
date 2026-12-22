import AbelFormalization.IdealHeight
import Mathlib.Algebra.MvPolynomial.Equiv
import Simultaneous.Height

/-!
# Height via the graph of a rational transformation

Introduce an extra indeterminate for each reciprocal rate. The original
ideal gains one unit of height per graph equation, provided its denominator
cancels in the enlarged ideal. Then exchange the two sets of symbols and
contract to the ring on the reciprocals. This bypasses inversion of the
jet transformation and the construction of a common Laurent localization.
-/

set_option autoImplicit false

noncomputable section
namespace KneserRates
open MvPolynomial

section Graph
variable {A : Type*} [CommRing A] {h : ℕ}
local notation "T" => MvPolynomial (Fin h) A

private def fixFirst (P : Ideal T) (j : ℕ) : T →+* MvPolynomial (Fin h) (T ⧸ P) :=
  eval₂Hom (C.comp ((Ideal.Quotient.mk P).comp C))
    (fun i => if i.val < j then C (Ideal.Quotient.mk P (X i)) else X i)

private theorem first_C (P : Ideal T) (j : ℕ) (a : A) :
    fixFirst P j (C a) = C (Ideal.Quotient.mk P (C a)) := by simp [fixFirst]

private theorem first_X (P : Ideal T) (j : ℕ) (i : Fin h) :
    fixFirst P j (X i) = if i.val < j then C (Ideal.Quotient.mk P (X i)) else X i := by
  simp [fixFirst]

private theorem first_mono (P : Ideal T) {j k : ℕ} (hjk : j ≤ k) :
    RingHom.ker (fixFirst P j) ≤ RingHom.ker (fixFirst P k) := by
  let f := eval₂Hom (R := T ⧸ P) C (fun i => fixFirst P k (X i))
  have he : f.comp (fixFirst P j) = fixFirst P k := by
    apply ringHom_ext
    · intro a; simp [first_C, f]
    · intro i
      by_cases hi : i.val < j
      · simp [first_X, hi, hi.trans_le hjk, f]
      · simp [first_X, hi, f]
  intro x hx
  change fixFirst P k x = 0
  rw [← he, RingHom.comp_apply, show fixFirst P j x = 0 from hx, map_zero]

private theorem first_end (P : Ideal T) : RingHom.ker (fixFirst P h) ≤ P := by
  have he : fixFirst P h = C.comp (Ideal.Quotient.mk P) := by
    apply ringHom_ext
    · intro a; simp [first_C]
    · intro i; simp [first_X, i.isLt]
  rw [he]
  intro x hx
  change C (σ := Fin h) (Ideal.Quotient.mk P x) = 0 at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp (C_eq_zero.mp hx)

private theorem first_step (P : Ideal T) (i : Fin h) (a b : A)
    (he : C a * X i - C b ∈ P) (ha : C a ∉ P) :
    RingHom.ker (fixFirst P i.val) < RingHom.ker (fixFirst P (i.val+1)) := by
  refine lt_of_le_of_ne (first_mono P (Nat.le_succ _)) ?_
  have h1 : C a * X i - C b ∈ RingHom.ker (fixFirst P (i.val+1)) := by
    change fixFirst _ _ _ = 0
    rw [map_sub, map_mul, first_C, first_C, first_X, ite_eq_left (by omega),
      ← map_mul, ← map_sub, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr he,
      map_zero]
  intro hEq
  rw [← hEq] at h1
  change fixFirst _ _ _ = 0 at h1
  rw [map_sub, map_mul, first_C, first_C, first_X, ite_eq_right (by omega)] at h1
  have h2 := congrArg (eval (fun _ => (0 : T ⧸ P))) h1
  have h3 := congrArg (eval (fun _ => (1 : T ⧸ P))) h1
  simp only [map_sub, map_mul, eval_C, eval_X, map_zero, mul_zero, zero_sub, neg_eq_zero] at h2
  simp only [map_sub, map_mul, eval_C, eval_X, map_zero, mul_one, h2, sub_zero] at h3
  exact ha (Ideal.Quotient.eq_zero_iff_mem.mp h3)

/-- Each denominator cancels modulo K. No primality of H or K is required. -/
theorem graph_lower [IsNoetherianRing A] (H : Ideal A) (K : Ideal T)
    (hle : H ≤ K.comap C)
    (hgraph : ∀ i : Fin h, ∃ a b : A, C a * X i - C b ∈ K ∧
      ∀ x : T, C a * x ∈ K → x ∈ K) :
    H.height + (h : ℕ∞) ≤ K.height := by
  rw [K.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun P hP => ?_
  have : P.IsPrime := hP.isPrime
  have pp (j : ℕ) : (RingHom.ker (fixFirst P j)).IsPrime := RingHom.ker_isPrime _
  have hb : H.map C ≤ RingHom.ker (fixFirst P 0) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change fixFirst P 0 (C x) = 0
    rw [first_C, Ideal.Quotient.eq_zero_iff_mem.mpr (hP.le (hle hx)), map_zero]
  have aux (j : ℕ) (hj : j ≤ h) : H.height + (j : ℕ∞) ≤ (RingHom.ker (fixFirst P j)).height := by
    induction j with
    | zero =>
      simpa [AbelFormalization.mvPolynomial_height_map_C] using Ideal.height_mono hb
    | succ j ih =>
      obtain ⟨a, b, he, hc⟩ := hgraph ⟨j, hj⟩
      have hn : C a ∉ P := by
        intro h'
        obtain ⟨x,hx,hprod⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hP h'
        exact hx (hc x hprod)
      have hh := first_step P ⟨j, hj⟩ a b (hP.le he) hn
      rw [Nat.cast_succ, ← add_assoc]
      exact (add_le_add (ih (by omega)) le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime hh)
  exact (aux h le_rfl).trans (Ideal.height_mono (first_end P))

end Graph

/-- Regard the two polynomial blocks in the opposite order. -/
theorem graph_upper {R ι : Type*} [CommRing R] [IsNoetherianRing R] [Finite ι]
    {h : ℕ} (K : Ideal (MvPolynomial (Fin h) (MvPolynomial ι R))) :
    K.height ≤ (K.comap (map C)).height + Nat.card ι := by
  let e := (commAlgEquiv R ι (Fin h)).toRingEquiv
  have he : (K.comap e).comap C = K.comap (map C) := by
    ext x
    change commAlgEquiv R ι (Fin h) (C x) ∈ K ↔ _
    rw [commAlgEquiv_C]; rfl
  rw [← he, ← e.height_comap K]
  exact AbelFormalization.mvPolynomial_height_le_comap_add_card _

end KneserRates
