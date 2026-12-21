module

public import SharpPfaffian.Geometry.AnalyticGraphs
public import SharpPfaffian.Geometry.Omitted
public import SharpPfaffian.Pfaffian.Main

@[expose] public section

/-!
# Proposition 11.1 with a separate choice of rule type for each row

`Triangular.Presented` takes a disjunction for each whole graph. Here the
disjunction is inside the quantifier over states. Ordinary prefix rules can
be singular or even discontinuous. Full-state rules obey the analytic
branch hypotheses. The same scalar tower and rate work in either case.
-/

set_option autoImplicit false

namespace SharpLN.Triangular.Mixed

open LN Presentation Filtration Extension Tower Set

noncomputable section

variable {A : Assignment} {p n F D : ℕ}
  {G : Set (RealSpace p)} {g : RealSpace p → RealSpace n}

/-- The causal slots of each rule see only the input and the current
prefix. No regularity assumption is imposed on these maps. -/
structure Prefix (A : Assignment) (G : Set (RealSpace p)) (g : RealSpace p → RealSpace n)
    (i : Fin n) (r : Fin p → Chain.Rule p n i) (F D : ℕ) : Prop where
  graph : ∀ k, Cost A ((r k).arity+1) (r k).graph F D
  attained : ∀ k x, x ∈ G → (r k).args x (g x) ∈ (r k).domain
  equation : ∀ x ∈ G, ∀ v, fderiv ℝ (fun y => g y i) x v =
    ∑ k, (r k).value ((r k).args x (g x)) * v k

/-- The allowance for analytic rows is exactly the one in `supplied_row`
for putting omitted arguments back into a charged graph. -/
structure Rows (A : Assignment) (G : Set (RealSpace p)) (g : RealSpace p → RealSpace n)
    (F D : ℕ) : Prop where
  arity : p+n ≤ F
  positive : 0 < D
  open_set : IsOpen G
  solution : ∀ x ∈ G, ContDiffAt ℝ 1 g x
  domain : Cost A p G F D
  row : ∀ i, (∃ r, Prefix A G g i r F D) ∨
    (∃ W q, AnalyticRow A G g i W q (widened F) (liftedDegree D))

/-- Used only for its history and substitution lemmas. No cost is ever
assigned to the auxiliary function of the input in this definition. -/
private def historyData (h : Rows A G g F D) : Chain.Data p n where
  domain := G
  open_set := h.open_set
  f := g
  solution := h.solution
  rule := fun i k => {
    arity := p
    slot := Sum.inl
    causal := fun _ _ he => by cases he
    domain := G
    value := fun x => fderiv ℝ (fun y => g y i) x (Pi.single k 1) }
  defined := fun _ _ _ hx => hx
  equation := by
    intro i x _ u
    conv_lhs => rw [← Finset.univ_sum_single u, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change _ = fderiv ℝ (fun y => g y i) x (Pi.single k 1) * u k
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

private theorem pay {a w K : ℕ} {X : Set (RealSpace a)} (ha : a ≤ K+2) (hw : w ≤ 3*K+5)
    (h : Test A K ((D+2)^K) w (fun x => x ∈ X)) :
    Cost A a X (K+2+rowFormat K) ((D+2)^(K+2+rowFormat K)) := by
  have hu : K+a+w ≤ K+2+rowFormat K := by unfold rowFormat; omega
  have hv : w ≤ rowFormat K := by unfold rowFormat; omega
  exact h.cost.enlarge hu ((Nat.mul_le_mul (by omega) hv).trans (prepare_degree D K _))

private theorem prefix_step (h : Rows A G g F D) (T : System A)
    {i : Fin n} {r : Fin p → Chain.Rule p n i} (hr : Prefix A G g i r F D)
    {j K : ℕ} (hF : F < K) (hb : (historyData h).budget (T.atom j) i.val K ((D+2)^K)) :
    Cost (T.atom (j+1)) (p+1) (sectionGraph G (fun x => g x i))
      (branchStep T j K) ((D+2)^branchStep T j K) := by
  let d := historyData h
  let B := K+2+rowFormat K
  have hn := h.arity
  have hl : D ≤ (D+2)^K := (show D ≤ (D+2)^1 by simp).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  have hK : K ≤ B := by unfold B; omega
  have hs : Scalar (T.atom j) G (fun x => g x i)
      (fun k => d.scalarDomain (r k)) (fun k => d.scalarRule (r k)) B ((D+2)^B) := by
    refine ⟨by omega, by positivity, h.open_set, fun x hx => contDiffAt_pi.mp (h.solution x hx) i,
      hb.1.enlarge hK (Nat.pow_le_pow_right (by omega) hK), ?_, ?_, ?_⟩
    · intro k
      have hc := (T.base j (hr.graph k)).enlarge hF.le hl
      have ht := d.scalar_test (r k) hb (by omega) hc ((T.sharp j).arity _ _ _ _ hc)
        Fin.castSucc (Fin.last (p+1))
      exact pay (by omega) (by omega) ht
    · intro k z hz
      refine ⟨hz.1, ?_⟩
      have he : z = Fin.snoc (Fin.init z) (d.f (Fin.init z) i) := by
        simpa [hz.2, d, historyData] using (Fin.snoc_init_self z).symm
      rw [he, d.attained _ hz.1]
      exact hr.attained k _ hz.1
    · intro x hx u
      rw [hr.equation x hx u]
      apply Finset.sum_congr rfl
      intro k _
      change _ = (r k).value (d.scalarArgs (r k) (Fin.snoc x (d.f x i))) * u k
      rw [d.attained _ hx]
      rfl
  have hu : B ≤ branchStep T j K := by
    have hm := branchFormat_large (T.rate j) (rowFormat K)
    unfold B branchStep prepareFormat
    unfold rowFormat at hm ⊢
    omega
  exact (T.scalar (.graph hs)).enlarge hu (Nat.pow_le_pow_right (by omega) hu)

private theorem stages (h : Rows A G g F D) (T : System A) (j : ℕ) :
    (historyData h).budget (T.atom j) j
      (rowBudget T (widened F) j) ((D+2)^rowBudget T (widened F) j) := by
  have hf (k) : widened F+1 ≤ rowBudget T (widened F) k :=
    rowBudget_depth T (widened F) (Nat.zero_le k)
  have hg (k) : F < rowBudget T (widened F) k :=
    (show F < widened F+1 by unfold widened; omega).trans_le (hf k)
  have hl (k) : liftedDegree D ≤ (D+2)^rowBudget T (widened F) k := by
    have hk := (show 2 ≤ widened F+1 by unfold widened; omega).trans (hf k)
    have hp : liftedDegree D ≤ (D+2)^2 := by unfold liftedDegree; nlinarith
    exact hp.trans (Nat.pow_le_pow_right (by omega) hk)
  have hd (k) := (T.base k h.domain).enlarge (hg k).le
    ((show D ≤ liftedDegree D by unfold liftedDegree; omega).trans (hl k))
  induction j with
  | zero => exact ⟨hd 0, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ j ih =>
    refine ⟨hd _, fun i hi => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | hi
    · have hk := rowBudget_depth T (widened F) (Nat.le_succ j)
      exact (T.retain (Nat.le_succ j) (ih.2 i hi)).enlarge hk (Nat.pow_le_pow_right (by omega) hk)
    rcases h.row i with ⟨r, hr⟩ | ⟨W, q, hr⟩
    · exact prefix_step h T hr (hg j) (by rw [hi]; exact ih)
    let K := rowBudget T (widened F) j
    have hk := (Nat.le_succ _).trans (hf j)
    have hy : AnalyticRow (T.atom j) G g i W q K ((D+2)^K) :=
      ⟨hr.open_set, (T.base j hr.domain).enlarge hk (hl j),
        fun k => (T.base j (hr.coefficient k)).enlarge hk (hl j),
        hr.analytic, hr.attained, hr.equation⟩
    have hx : Previous (T.atom j) G g i K ((D+2)^K) := fun k hk => ih.2 k (lt_of_lt_of_eq hk hi)
    have hp := (Nat.succ_le_succ h.arity).trans (hg j)
    have hs := T.scalar (hy.prepare (T.sharp j).cells h.open_set h.solution hp (hd j) hx)
    exact hs.enlarge (Nat.le_add_right _ _)
      ((power_twice D K _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)))

/-- Charge the same widened format as for omitted arguments.
Writing the constant first leaves the recursion depth symbolic. -/
def rate (T : System A) (F : ℕ) := outputRate T (2+2*F)

private theorem costs_of_history (T : System A) (d : Chain.Data p n)
    {K : ℕ} (hn : p+n ≤ F) (hf : F < K) (hb : d.budget (T.atom n) n K ((D+2)^K)) :
    Cost (T.atom n) (p+n) d.graph (K+2+rowFormat K) ((D+2)^(K+2+rowFormat K)) ∧
    ∀ b a (s : Fin a → Fin (p+b) ⊕ Fin n) (B : Set (RealSpace a)),
      p+b ≤ F → Cost A a B F D →
        Cost (T.atom n) (p+b) (d.test s B) (K+2+rowFormat K) ((D+2)^(K+2+rowFormat K)) := by
  constructor
  · exact pay (by omega) (by omega) (d.graph_test hb (by omega))
  · intro b a s B hw hB
    have hl : D ≤ (D+2)^K := (show D ≤ (D+2)^1 by simp).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    have hc := (T.base n hB).enlarge hf.le hl
    exact pay (by omega) (by omega)
      (d.output_test s B hb (by omega) hc ((T.sharp n).arity _ _ _ _ hc))

theorem estimates (T : System A) (h : Rows A G g F D) :
    Cost (T.atom n) (p+n)
      {z | project (left p n) z ∈ G ∧ project (right p n) z = g (project (left p n) z)}
      (rate T F) ((D+2)^rate T F) ∧
    ∀ b a (s : Fin a → Fin (p+b) ⊕ Fin n) (B : Set (RealSpace a)),
      p+b ≤ F → Cost A a B F D → Cost (T.atom n) (p+b)
        {z | project (left p b) z ∈ G ∧ Chain.read s z (g (project (left p b) z)) ∈ B}
        (rate T F) ((D+2)^rate T F) := by
  let d := historyData h
  have hn := h.arity
  have ht := stages h T n
  let L := 2+2*F
  have hw : widened F = L := Nat.add_comm _ _
  rw [hw] at ht
  have hfL : F ≤ L := by unfold L; omega
  let K := analyticRate T L
  have hf : F < K := (Nat.succ_le_succ hfL).trans (analyticRate_large T L)
  have hk : rowBudget T L n ≤ K :=
    rowBudget_depth T L (show n ≤ L by omega)
  have hb : d.budget (T.atom n) n K ((D+2)^K) :=
    ⟨ht.1.enlarge hk (Nat.pow_le_pow_right (by omega) hk),
      fun i hi => (ht.2 i hi).enlarge hk (Nat.pow_le_pow_right (by omega) hk)⟩
  exact costs_of_history (K := K) (D := D) T d hn hf hb

inductive Graphs (A : Assignment) : Assignment where
  | joint {p n F D : ℕ} {G : Set (RealSpace p)} {g : RealSpace p → RealSpace n} :
      Rows A G g F D → Graphs A (p+n)
        {z | project (left p n) z ∈ G ∧ project (right p n) z = g (project (left p n) z)} F D
  | test {p n F D b a : ℕ} {G : Set (RealSpace p)} {g : RealSpace p → RealSpace n}
      (s : Fin a → Fin (p+b) ⊕ Fin n) (B : Set (RealSpace a)) :
      Rows A G g F D → p+b ≤ F → Cost A a B F D → Graphs A (p+b)
        {z | project (left p b) z ∈ G ∧ Chain.read s z (g (project (left p b) z)) ∈ B} F D

/-- One tower works for any choice of predicates from these systems.
The target language can omit the auxiliary scalar graphs. -/
theorem mixed_extension (L A : Assignment) (H : ℕ → ℕ) (hs : Sharp L A H) (hp : Primrec H) :
    ∃ T : System A, Primrec (rate T) ∧ Monotone (rate T) ∧
      ∀ M : Assignment, (∀ n X F D, M n X F D → Graphs A n X F D) →
        Conversion T (adjoin A M) (rate T) ∧ Pfaffian.General (adjoin A M) := by
  obtain ⟨_, _, ht⟩ := Pfaffian.relative_extension
  obtain ⟨T⟩ := (ht _ _ _ hs hp).1
  have pr : Primrec (rate T) := (outputRate_primrec T).comp
    (Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp (.const 2) .id))
  have mo : Monotone (rate T) := fun _ _ h =>
    outputRate_mono T (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)
  refine ⟨T, pr, mo, fun M hm => ?_⟩
  have hc : Conversion T (adjoin A M) (rate T) := by
    constructor
    · rintro n X F D (hx | hx)
      · exact hs.arity _ _ _ _ hx
      · cases hm _ _ _ _ hx with
        | joint h => exact h.arity
        | test _ _ _ hw _ => exact hw
    · rintro n X F (hx | hx)
      · exact hs.zero _ _ _ hx
      · cases hm _ _ _ _ hx with
        | joint h => exact h.positive.false.elim
        | test _ _ h _ _ => exact h.positive.false.elim
    · intro m X F D hx _
      have hf : F < rate T F := (show F < 2+2*F+1 by omega).trans_le
        (outputRate_large T _)
      rcases hx with hx | hx
      · exact (T.base _ hx).enlarge hf.le
          ((show D ≤ (D+2)^1 by simp).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      cases hm _ _ _ _ hx with
      | joint h =>
        have := h.arity
        exact T.retain (by omega) (estimates T h).1
      | test s B h hw he =>
        have := h.arity
        exact T.retain (by omega) ((estimates T h).2 _ _ s B hw he)
  obtain ⟨_, _, pp, hh⟩ := hc.effective pr mo
  exact ⟨hc, _, _, _, Pfaffian.complete_filtration pp hh⟩

theorem ln_mixed_extension :
    ∃ (A : Assignment) (H : ℕ → ℕ) (T : System A), Sharp LNGraphs A H ∧ Primrec H ∧
      Primrec (rate T) ∧ Monotone (rate T) ∧
      ∀ M : Assignment, (∀ n X F D, M n X F D → Graphs A n X F D) →
        Conversion T (adjoin A M) (rate T) ∧ Pfaffian.General (adjoin A M) := by
  obtain ⟨A, H, hp, hs⟩ := ln_base
  obtain ⟨T, ht⟩ := mixed_extension _ _ _ hs hp
  exact ⟨A, H, T, hs, hp, ht⟩

#print axioms estimates
#print axioms ln_mixed_extension

end
end SharpLN.Triangular.Mixed
