import PlaneBezout
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Order.IntermediateValue

/-!
# The parameter intervals of the real Legendre oval

Use the roots of `p'` and `q` as vertical cuts, including those outside
the domain. Between two admissible parameters with no intervening cut,
Rolle's theorem puts the entire segment in the domain. For the zero test
we need only the roots of `p'`. Grouping parameters by the number of
these roots strictly to their left covers the domain, critical points
included, by at most `d` intervals.
-/

noncomputable section

open PlaneBezout MvPolynomial Set

namespace OvalDomain

/-! ## Embedding the parameter polynomials into the test plane -/

def embed : Polynomial ℝ →ₐ[ℝ] Poly := Polynomial.aeval (X 0)

@[simp] theorem eval_embed (p : Polynomial ℝ) (x : Point) :
    eval x (embed p) = p.eval (x 0) := by
  change MvPolynomial.aeval x (Polynomial.aeval (X 0 : Poly) p) = _
  rw [← AlgHom.comp_apply, ← Polynomial.aeval_algHom, aeval_X]
  rfl

theorem degree_embed (p : Polynomial ℝ) : (embed p).totalDegree ≤ p.natDegree := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow, map_sum]
  apply totalDegree_finsetSum_le
  intro i hi
  rw [map_mul, map_pow, embed, Polynomial.aeval_C, Polynomial.aeval_X]
  change (C (p.coeff i) * X 0 ^ i : Poly).totalDegree ≤ p.natDegree
  exact (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, totalDegree_X_pow, zero_add]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

@[simp] theorem horizontal (p : Polynomial ℝ) : pderiv 1 (embed p) = 0 := by
  induction p using Polynomial.induction_on with
  | C a => simp [embed]
  | add p q hp hq => rw [map_add, map_add, hp, hq, zero_add]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, pderiv_mul, h]
    simp [embed]

@[simp] theorem derivative (p : Polynomial ℝ) :
    pderiv 0 (embed p) = embed p.derivative := by
  induction p using Polynomial.induction_on with
  | C a => simp [embed]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, pderiv_mul, h, Polynomial.derivative_mul]
    simp [embed]

/-- A polynomial with identically zero vertical derivative involves only the abscissa. -/
theorem vertical_eval (P : Poly) (h : pderiv 1 P = 0) (x y : ℝ) :
    eval ![x, y] P = eval ![x, 0] P := by
  have hn : (1 : Fin 2) ∉ P.vars := by
    intro hv
    obtain ⟨m, hm, h1⟩ := (mem_vars_iff_mem_support _).mp hv
    let n := m - Finsupp.single 1 1
    have he : n + Finsupp.single 1 1 = m := tsub_add_cancel_of_le <|
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h1))
    have hc := coeff_pderiv (i := 1) P n
    rw [h, he] at hc
    have hn' : (n 1 : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
    exact mul_ne_zero (mem_support_iff.mp hm) hn' hc.symm
  refine eval₂Hom_congr' rfl ?_ rfl
  intro i hi _
  fin_cases i
  · rfl
  · exact (hn hi).elim

/-! ## The exceptional parameters -/

def domain (p : Polynomial ℝ) : Set ℝ := {x | p.eval x ∈ Ioo 0 1}

def cuts (p q : Polynomial ℝ) : Finset ℝ :=
  p.derivative.roots.toFinset ∪ q.roots.toFinset

def good (p q : Polynomial ℝ) : Set ℝ := domain p \ (↑(cuts p q) : Set ℝ)

variable {d : ℕ} {p q : Polynomial ℝ}

theorem mem_cuts (hp : p.derivative ≠ 0) (hq : q ≠ 0) (x : ℝ) :
    x ∈ cuts p q ↔ p.derivative.eval x = 0 ∨ q.eval x = 0 := by
  simp [cuts, Polynomial.mem_roots hp, Polynomial.mem_roots hq, Polynomial.IsRoot]

theorem card_roots (p : Polynomial ℝ) : p.roots.toFinset.card ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans p.card_roots'

theorem card_cuts (hd : 1 ≤ d) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (cuts p q).card ≤ 2*d-1 := by
  unfold cuts
  refine (Finset.card_union_le _ _).trans ?_
  have := (card_roots p.derivative).trans p.natDegree_derivative_le
  have := card_roots q
  omega

theorem good_open (p q : Polynomial ℝ) : IsOpen (good p q) :=
  (isOpen_Ioo.preimage p.differentiable.continuous).sdiff (cuts p q).finite_toSet.isClosed

theorem cuts_out (p q : Polynomial ℝ) : ∀ t ∈ cuts p q, t ∉ good p q :=
  fun _ ht hg => hg.2 ht

/-! ## Monotonicity intervals -/

/-- Only the open interval must avoid critical points. -/
private theorem segment {a b : ℝ} (ha : a ∈ domain p) (hb : b ∈ domain p)
    (hab : a ≤ b) (h : ∀ t ∈ Ioo a b, p.derivative.eval t ≠ 0) :
    Icc a b ⊆ domain p := by
  have hc := p.differentiable.continuous
  have hinj : InjOn (fun x => p.eval x) (Icc a b) := by
    intro x hx y hy hxy
    wlog hle : x ≤ y generalizing x y
    · exact (this hy hx hxy.symm (le_of_not_ge hle)).symm
    rcases hle.eq_or_lt with he | hlt
    · exact he
    obtain ⟨t, ht, hz⟩ := exists_deriv_eq_zero hlt hc.continuousOn hxy
    rw [p.deriv] at hz
    exact (h t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩ hz).elim
  have hl : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hr : b ∈ Icc a b := ⟨hab, le_rfl⟩
  intro x hx
  rcases hc.continuousOn.strictMonoOn_of_injOn_Icc' hab hinj with hu | hu
  · exact ⟨ha.1.trans_le (hu.monotoneOn hl hx hx.1),
      (hu.monotoneOn hx hr hx.2).trans_lt hb.2⟩
  · exact ⟨hb.1.trans_le (hu.antitoneOn hx hr hx.2),
      (hu.antitoneOn hl hx hx.1).trans_lt ha.2⟩

/-- Every gap between good parameters contains a cut. -/
theorem sep (hp : p.derivative ≠ 0) (q : Polynomial ℝ) :
    ∀ a ∈ good p q, ∀ b ∈ good p q, a < b → ¬ Icc a b ⊆ good p q →
      ∃ t ∈ cuts p q, a < t ∧ t < b := by
  intro a ha b hb hab hgap
  by_contra h
  have avoid : ∀ t ∈ Icc a b, t ∉ cuts p q := by
    intro t ht ht'
    exact h ⟨t, ht', lt_of_le_of_ne ht.1 (fun he => ha.2 (he ▸ ht')),
      lt_of_le_of_ne ht.2 (fun he => hb.2 (he ▸ ht'))⟩
  have H : Icc a b ⊆ domain p := by
    refine segment ha.1 hb.1 hab.le ?_
    intro t ht he
    apply avoid t (Ioo_subset_Icc_self ht)
    exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr he))
  exact hgap (fun t ht => ⟨H ht, avoid t ht⟩)

private def left (s : Finset ℝ) (x : ℝ) : Finset ℝ := s.filter (· < x)

private theorem left_mono (s : Finset ℝ) : Monotone (left s) := by
  intro x y h t ht
  obtain ⟨hs, htx⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨hs, htx.trans_le h⟩

/-- The domain including its critical points is covered by at most `d` intervals. -/
theorem cover (hd : 1 ≤ d) (hp : p.natDegree ≤ d) :
    ∃ I : Fin d → Set ℝ, (∀ i, (I i).OrdConnected) ∧ (⋃ i, I i) = domain p := by
  let s := p.derivative.roots.toFinset
  have hs : s.card < d := by
    have := (card_roots p.derivative).trans p.natDegree_derivative_le
    unfold s
    omega
  let I (i : Fin d) := {x ∈ domain p | (left s x).card = i.val}
  refine ⟨I, ?_, ?_⟩
  · intro i
    refine ordConnected_iff.mpr ?_
    intro a ha b hb hab x hx
    have he : left s a = left s b :=
      Finset.eq_of_subset_of_card_le (left_mono s hab) (hb.2.trans ha.2.symm).le
    have hx' : left s x = left s b := by
      refine le_antisymm (left_mono s hx.2) ?_
      rw [← he]
      exact left_mono s hx.1
    refine ⟨?_, by rw [hx', hb.2]⟩
    by_cases h : p.derivative = 0
    · have heval : p.eval x = p.eval a := by rw [Polynomial.eq_C_of_derivative_eq_zero h]; simp
      change p.eval x ∈ Ioo 0 1
      rw [heval]
      exact ha.1
    refine segment ha.1 hb.1 hab ?_ hx
    intro t ht hz
    have ht' : t ∈ left s b := Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h).mpr hz), ht.2⟩
    rw [← he] at ht'
    exact ht.1.not_gt (Finset.mem_filter.mp ht').2
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨_, hx, _⟩
      exact hx
    · intro hx
      have hlt : (left s x).card < d := (Finset.card_filter_le _ _).trans_lt hs
      exact ⟨⟨_, hlt⟩, hx, rfl⟩

end OvalDomain
