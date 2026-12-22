import OvalStatement
import RolleComparison
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Counting components of a test on the Legendre oval

We cover the test set by finitely many order-connected sets, allowing
singletons and the empty set. This avoids counting infinitely many points
when the test vanishes on an interval. The conclusion counts the actual
connected components in the usual topology of the real line.
-/

noncomputable section

namespace LegendreBound

open Set PlaneBezout MvPolynomial

/-- A cover by at most `n` intervals, with no points outside `s`. -/
def Cover (s : Set ℝ) (n : ℕ) : Prop :=
  ∃ t : Finset (Set ℝ), t.card ≤ n ∧ (∀ u ∈ t, u.OrdConnected) ∧
    ∀ x, x ∈ s ↔ ∃ u ∈ t, x ∈ u

namespace Cover

variable {s t : Set ℝ} {m n : ℕ}

theorem enlarge (h : Cover s m) (hle : m ≤ n) : Cover s n := by
  obtain ⟨u, hu, hc, hs⟩ := h
  exact ⟨u, hu.trans hle, hc, hs⟩

theorem union (hs : Cover s m) (ht : Cover t n) : Cover (s ∪ t) (m + n) := by
  classical
  obtain ⟨a, ha, ha', ea⟩ := hs
  obtain ⟨b, hb, hb', eb⟩ := ht
  refine ⟨a ∪ b, (Finset.card_union_le _ _).trans (Nat.add_le_add ha hb), ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · exact ha' u h
    · exact hb' u h
  · intro x
    simp only [mem_union, ea, eb, Finset.mem_union]
    aesop

theorem interval (hs : s.OrdConnected) : Cover s 1 := by
  exact ⟨{s}, by simp, by simpa, by simp⟩

theorem points (hs : s.Finite) : Cover s s.ncard := by
  classical
  refine ⟨hs.toFinset.image (fun x => ({x} : Set ℝ)), ?_, ?_, ?_⟩
  · simpa [Set.ncard_eq_toFinset_card s hs] using
      (Finset.card_image_le (s := hs.toFinset) (f := fun x => ({x} : Set ℝ)))
  · rintro u hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    exact ordConnected_singleton
  · simp

theorem family {k : ℕ} (s : Fin k → Set ℝ) (n : Fin k → ℕ)
    (h : ∀ i, Cover (s i) (n i)) : Cover (⋃ i, s i) (∑ i, n i) := by
  classical
  choose a ha hc he using h
  refine ⟨Finset.univ.biUnion a, Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun i _ => ha i), ?_, ?_⟩
  · intro u hu
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
    exact hc i u hi
  · intro x
    simp only [mem_iUnion, he, Finset.mem_biUnion, Finset.mem_univ, true_and]
    aesop

theorem intervals {k : ℕ} (s : Fin k → Set ℝ) (h : ∀ i, (s i).OrdConnected) :
    Cover (⋃ i, s i) k := by
  simpa using family s (fun _ => 1) (fun i => interval (h i))

theorem counted (h : Cover s n) : (components s).Finite ∧ (components s).ncard ≤ n := by
  classical
  obtain ⟨a, ha, hc, he⟩ := h
  let rep (u : Set ℝ) := if h : u.Nonempty then h.choose else 0
  let c (u : Set ℝ) := connectedComponentIn s (rep u)
  have sub : components s ⊆ ↑(a.image c) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, xu⟩ := (he x).mp hx
    have hn : u.Nonempty := ⟨x, xu⟩
    have hr : rep u ∈ u := by simpa [rep, hn] using hn.choose_spec
    have us : u ⊆ s := fun y hy => (he y).mpr ⟨u, hu, hy⟩
    exact Finset.mem_image.mpr ⟨u, hu, connectedComponentIn_eq
      ((hc u hu).isPreconnected.subset_connectedComponentIn hr us xu)⟩
  refine ⟨(a.image c).finite_toSet.subset sub, (Set.ncard_le_ncard sub).trans ?_⟩
  simpa only [Set.ncard_coe_finset] using (Finset.card_image_le (f := c) (s := a)).trans ha

end Cover

/-- Substitution on a polynomial graph, used when the ordinate is polynomial. -/
def substitute (P : Poly) (g : Polynomial ℝ) : Polynomial ℝ :=
  eval₂ Polynomial.C ![Polynomial.X, g] P

theorem substitute_eval (P : Poly) (g : Polynomial ℝ) (x : ℝ) :
    (substitute P g).eval x = eval ![x, g.eval x] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [substitute]
  | add P Q hP hQ => simpa [substitute] using congrArg₂ (· + ·) hP hQ
  | mul_X P i ih =>
    unfold substitute at ih ⊢
    fin_cases i <;> simp [ih]

theorem substitute_degree (P : Poly) (g : Polynomial ℝ) {d : ℕ}
    (hd : 1 ≤ d) (hg : g.natDegree ≤ d) :
    (substitute P g).natDegree ≤ d * P.totalDegree := by
  classical
  rw [substitute, eval₂_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ i ∈ e.support, d * e i := by
      apply Finset.sum_le_sum
      intro i _
      have h : (![Polynomial.X, g] i).natDegree ≤ d := by
        fin_cases i
        · simpa using hd
        · exact hg
      exact Polynomial.natDegree_pow_le.trans (by simpa [mul_comm] using Nat.mul_le_mul_left (e i) h)
    _ = d * (∑ i ∈ e.support, e i) := (Finset.mul_sum _ _ _).symm
    _ ≤ d * P.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree he)

theorem polynomial_points {s : Set ℝ} (g : Polynomial ℝ) (hg : g ≠ 0)
    (hs : ∀ x ∈ s, g.eval x = 0) : Cover s g.natDegree := by
  classical
  have h : s ⊆ ↑g.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr (hs x hx))
  apply (Cover.points (g.roots.toFinset.finite_toSet.subset h)).enlarge
  refine (Set.ncard_le_ncard h).trans ?_
  simpa using (Multiset.toFinset_card_le g.roots).trans (Polynomial.card_roots' g)

end LegendreBound
