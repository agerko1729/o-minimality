import OvalComponents
import OvalDomain
import GraphCount

/-!
# A global component bound for tests on the real Legendre oval

On the admissible intervals away from the zeros of p' and q, count
critical points and regular graphs for each irreducible factor. Add
the omitted parameters just once after forming the union.
-/

noncomputable section

namespace LegendreBound

open Set MvPolynomial PlaneBezout LegendreComparison OvalDomain

private def ordinate (p q : Polynomial ℝ) (x : ℝ) :=
  q.eval x * (4 * SharpPeriods.Legendre.K (p.eval x))

private def hits (U : Set ℝ) (Y : ℝ → ℝ) (P : Poly) :=
  {x ∈ U | eval ![x, Y x] P = 0}

private def cost (d m : ℕ) := 6*m^2 + (9*d-8)*m

private theorem cost_mono (d : ℕ) {m n : ℕ} (h : m ≤ n) : cost d m ≤ cost d n := by
  unfold cost
  gcongr

private theorem cost_add (d m n : ℕ) : cost d m + cost d n ≤ cost d (m+n) := by
  unfold cost
  nlinarith

private theorem cost_pays (d m : ℕ) (hd : 1 ≤ d) : d*m ≤ cost d m :=
  (Nat.mul_le_mul_right m (show d ≤ 9*d-8 by omega)).trans (Nat.le_add_left _ _)

private theorem domain_cover {d : ℕ} {p : Polynomial ℝ} (hd : 1 ≤ d) (hp : p.natDegree ≤ d) :
    Cover (domain p) d := by
  obtain ⟨I, hI, he⟩ := OvalDomain.cover hd hp
  exact he ▸ Cover.intervals I hI

private theorem empty_cover (n : ℕ) : Cover ∅ n := by
  exact ⟨∅, by simp, by simp, by simp⟩

/-- If the ordinate is polynomial, an identically vanishing restriction
contributes just the domain intervals. -/
private theorem polynomial_test {d : ℕ} {p q : Polynomial ℝ} (P : Poly)
    (hd : 1 ≤ d) (hp : p.natDegree ≤ d)
    (g : Polynomial ℝ) (hg : g.natDegree ≤ d) (he : ∀ x, ordinate p q x = g.eval x) :
    Cover (test p q P) (max d (d * P.totalDegree)) := by
  have hy (x : ℝ) : eval ![x, ordinate p q x] P = (substitute P g).eval x := by
    rw [substitute_eval, he]
  change Cover (hits (domain p) (ordinate p q) P) _
  by_cases hz : substitute P g = 0
  · have : hits (domain p) (ordinate p q) P = domain p := by ext; simp [hits, hy, hz]
    rw [this]
    exact (domain_cover hd hp).enlarge (le_max_left _ _)
  · apply (polynomial_points (substitute P g) hz ?_).enlarge
      ((substitute_degree P g hd hg).trans (le_max_right _ _))
    exact fun x hx => (hy x).symm.trans hx.2

private theorem vertical (U : Set ℝ) (Y : ℝ → ℝ) (P : Poly)
    (hP : P ≠ 0) (hv : pderiv 1 P = 0) : Cover (hits U Y P) P.totalDegree := by
  have he (x y : ℝ) : eval ![x, y] P = (substitute P 0).eval x := by
    rw [substitute_eval, Polynomial.eval_zero, vertical_eval P hv x y]
  have hne : substitute P 0 ≠ 0 := by
    intro hz
    apply hP
    apply MvPolynomial.funext
    intro v
    have e : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [e, he, hz]
    simp
  have hdeg : (substitute P 0).natDegree ≤ P.totalDegree := by
    simpa using substitute_degree P 0 (d := 1) le_rfl (by simp)
  exact (polynomial_points _ hne (fun x hx => (he x (Y x)).symm.trans hx.2)).enlarge hdeg

private def criticalHits (U : Set ℝ) (Y : ℝ → ℝ) (Q : Poly) :=
  {x ∈ hits U Y Q | eval ![x, Y x] (pderiv 1 Q) = 0}

private theorem critical_cover (U : Set ℝ) (Y : ℝ → ℝ) (Q : Poly)
    (hQ : Irreducible Q) (hv : pderiv 1 Q ≠ 0) :
    Cover (criticalHits U Y Q) (Q.totalDegree*(Q.totalDegree-1)) := by
  obtain ⟨hf, hn⟩ := critical Q Q.totalDegree le_rfl hQ hv
  have h : criticalHits U Y Q ⊆ (fun z : Point => z 0) '' common Q (pderiv 1 Q) := by
    intro x hx
    exact ⟨![x, Y x], ⟨hx.1.2, hx.2⟩, rfl⟩
  exact (Cover.points ((hf.image _).subset h)).enlarge
    ((ncard_le_ncard h (hf.image _)).trans ((ncard_image_le hf).trans hn))

private theorem value_embed (y : ℝ → ℝ) (p : Polynomial ℝ) (x : ℝ) :
    value y (embed p) x = p.eval x := by simp [value, xy]

/-- For the identity case, use one interval per piece; otherwise use
one singleton per intersection. -/
private theorem regular_cover (Q : Poly) (hQ : Irreducible Q) {p q : Polynomial ℝ}
    {d k : ℕ} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hnp : p.derivative ≠ 0) (hnq : q ≠ 0)
    (I : Fin k → Set ℝ) (y : Fin k → ℝ → ℝ)
    (ho : ∀ i, IsOpen (I i)) (hc : ∀ i, (I i).OrdConnected) (hs : ∀ i, I i ⊆ good p q)
    (hg : ∀ i x, x ∈ I i → DifferentiableAt ℝ (y i) x ∧ value (y i) Q x = 0 ∧
      value (y i) (pderiv 1 Q) x ≠ 0)
    (hdis : ∀ i j x x', x ∈ I i → x' ∈ I j → xy (y i) x = xy (y j) x' → i = j) :
    Cover (⋃ i, {x ∈ I i | y i x = ordinate p q x})
      (Q.totalDegree*(5*d+3*Q.totalDegree-5) + 2*k) := by
  have nonzero (i) (x) (hx : x ∈ I i) : p.derivative.eval x ≠ 0 ∧ q.eval x ≠ 0 := by
    have h : x ∉ cuts p q := (hs i hx).2
    rw [mem_cuts hnp hnq x, not_or] at h
    exact h
  have hr (i) : Regular (I i) Q (embed p) (embed q) (y i) := by
    refine ⟨ho i, fun x h => (hg i x h).1, fun x h => (hg i x h).2.1,
      fun x h => (hg i x h).2.2, horizontal p, ?_, ?_⟩
    · intro x hx
      rw [OvalDomain.derivative, value_embed]
      exact (nonzero i x hx).1
    · intro x hx
      rw [value_embed]
      exact (nonzero i x hx).2
  have rangeP (i) (x) (hx : x ∈ I i) : value (y i) (embed p) x ∈ Ioo 0 1 := by
    rw [value_embed]
    exact (hs i hx).1
  obtain ⟨hi, hf⟩ := pieces Q (embed p) (embed q) d Q.totalDegree k
    ((degree_embed p).trans hp) ((degree_embed q).trans hq) le_rfl hQ
    I y (fun _ => 1) hr hc rangeP hdis
  let S (i : Fin k) := intersections (I i) (value (y i) (embed p))
    (value (y i) (embed q)) (y i) 1
  have he (i) : {x ∈ I i | y i x = ordinate p q x} = S i := by
    ext x
    simp [S, intersections, oval, value_embed, ordinate, mul_comm]
  simp_rw [he]
  by_cases h : Q ∣ numerator Q (embed p) (embed q)
  · have hc' (i : Fin k) : (S i).OrdConnected := by
      rcases hi h i with h' | h'
      · change S i = I i at h'
        rw [h']; exact hc i
      · constructor
        intro a ha b hb x hx
        have e : a = b := h' ha hb
        rw [← e] at hx
        exact (le_antisymm hx.1 hx.2) ▸ ha
    exact (Cover.intervals S hc').enlarge (by omega)
  · obtain ⟨hS, _, hsum⟩ := hf h
    exact (Cover.family S (fun i => (S i).ncard) (fun i => Cover.points (hS i).2)).enlarge hsum

private theorem cost_identity (d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) :
    m*(m-1) + (m*(5*d+3*m-5) + 2*(m^2+m*(2*d-1))) = cost d m := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  unfold cost
  rw [show a.succ = a+1 from rfl, show b.succ = b+1 from rfl,
    show b+1-1 = b by omega, show 2*(a+1)-1 = 2*a+1 by omega,
    show 5*(a+1)+3*(b+1)-5 = 5*a+3*(b+1) by omega,
    show 9*(a+1)-8 = 9*a+1 by omega]
  ring

private theorem factor (Q : Poly) (hQ : Irreducible Q) {p q : Polynomial ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hnp : p.derivative ≠ 0) (hnq : q ≠ 0) :
    Cover (hits (good p q) (ordinate p q) Q) (cost d Q.totalDegree) := by
  by_cases hv : pderiv 1 Q = 0
  · exact (vertical _ _ Q hQ.ne_zero hv).enlarge
      ((Nat.le_mul_of_pos_left _ hd).trans (cost_pays _ _ hd))
  let U := good p q
  let Y := ordinate p q
  obtain ⟨k, I, y, hk, ho, hc, hs, hg, hdis, hall⟩ :=
    decompose Q hQ hv U (good_open p q) (cuts p q) (cuts_out p q) (sep hnp q)
  have he : hits U Y Q = criticalHits U Y Q ∪ ⋃ i, {x ∈ I i | y i x = Y x} := by
    ext x
    constructor
    · intro hx
      by_cases h : eval ![x, Y x] (pderiv 1 Q) = 0
      · exact Or.inl ⟨hx, h⟩
      · obtain ⟨i, hi, hy⟩ := hall x hx.1 (Y x) hx.2 h
        exact Or.inr (mem_iUnion.mpr ⟨i, hi, hy⟩)
    · rintro (hx | hx)
      · exact hx.1
      · obtain ⟨i, hi, hy⟩ := mem_iUnion.mp hx
        exact ⟨hs i hi, by rw [← hy]; exact (hg i x hi).2.1⟩
  change Cover (hits U Y Q) _
  rw [he]
  have hreg := regular_cover Q hQ hp hq hnp hnq I y ho hc hs hg hdis
  apply ((critical_cover U Y Q hQ hv).union hreg).enlarge
  have hm := degree_vertical hv
  rw [← cost_identity _ _ hd (by omega)]
  have hn := card_cuts hd hp hq
  gcongr
  exact hk.trans (by gcongr)

/-- Repeated factors may be counted repeatedly. Superadditivity of the
quadratic cost and additivity of total degree suffice. -/
private theorem all_factors {p q : Polynomial ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hnp : p.derivative ≠ 0) (hnq : q ≠ 0) (P : Poly) :
    P ≠ 0 → Cover (hits (good p q) (ordinate p q) P) (cost d P.totalDegree) := by
  let U := good p q
  let Y := ordinate p q
  change P ≠ 0 → Cover (hits U Y P) _
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact fun h => (h rfl).elim
  | unit u hu =>
    intro _
    have he : hits U Y u = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (hu.map (eval ![x, Y x])).ne_zero hx.2
    rw [he]
    exact empty_cover _
  | mul a i ha hi ih =>
    intro _
    have he : hits U Y (i*a) = hits U Y i ∪ hits U Y a := by
      ext; simp [hits, mul_eq_zero, and_or_left]
    rw [he, totalDegree_mul_of_isDomain hi.ne_zero ha]
    exact ((factor i hi hd hp hq hnp hnq).union (ih ha)).enlarge (cost_add _ _ _)

/-- The exceptional parameters are counted once across all factors. -/
private theorem covered {d r : ℕ} (hd : 1 ≤ d)
    (p q : Polynomial ℝ) (P : Poly)
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hP : P.totalDegree ≤ r) :
    Cover (test p q P) (cost d r + (2*d-1)) := by
  have hd' : d ≤ cost d r + (2*d-1) := by omega
  by_cases h0 : P = 0
  · have he : test p q P = domain p := by ext; simp [test, domain, h0]
    rw [he]; exact (domain_cover hd hp).enlarge hd'
  have hpoly : max d (d * P.totalDegree) ≤ cost d r + (2*d-1) :=
    max_le hd' (((Nat.mul_le_mul_left d hP).trans (cost_pays d r hd)).trans
      (Nat.le_add_right _ _))
  by_cases hnq : q = 0
  · apply (polynomial_test P hd hp 0 (by simp) ?_).enlarge hpoly
    intro x; simp [ordinate, hnq]
  by_cases hnp : p.derivative = 0
  · let c := 4 * SharpPeriods.Legendre.K (p.coeff 0)
    apply (polynomial_test P hd hp (Polynomial.C c * q)
      ((Polynomial.natDegree_C_mul_le c q).trans hq) ?_).enlarge hpoly
    intro x
    have h : p.eval x = p.coeff 0 := by
      nth_rw 1 [Polynomial.eq_C_of_derivative_eq_zero hnp]
      simp
    simp [ordinate, c, h, mul_comm]
  let E := test p q P ∩ ↑(cuts p q)
  have hsub : E ⊆ ↑(cuts p q) := inter_subset_right
  have hE : Cover E (2*d-1) := by
    apply (Cover.points ((cuts p q).finite_toSet.subset hsub)).enlarge
    refine (ncard_le_ncard hsub).trans ?_
    simpa using card_cuts hd hp hq
  have he : test p q P = hits (good p q) (ordinate p q) P ∪ E := by
    ext x
    by_cases h : x ∈ cuts p q <;> simp [E, hits, good, domain, ordinate, test, h]
  rw [he]
  exact ((all_factors hd hp hq hnp hnq P h0).enlarge (cost_mono d hP)).union hE

theorem upper : UpperBound := by
  intro d r hd _ p q P hp hq hP
  obtain ⟨hf, hn⟩ := (covered hd p q P hp hq hP).counted
  unfold cost at hn
  exact ⟨hf, by omega⟩

theorem constant_bound : ConstantBound := by
  intro d hd p q P hp hP
  have hc := totalDegree_eq_zero_iff_eq_C.mp hP
  by_cases h : P.coeff 0 = 0
  · have he : test p q P = domain p := by
      rw [hc, h]; ext; simp [test, domain]
    rw [he]; exact (domain_cover hd hp).counted
  · have he : test p q P = ∅ := by
      rw [hc]; ext; simp [test, h]
    rw [he]; exact (empty_cover d).counted

theorem example107 : Example107 := upper 5 2 (by decide) (by decide)

theorem period107 : Period107 := by
  intro p q P hp hq hP s
  have he : s = test p q P := by
    ext x
    by_cases h : p.eval x ∈ Ioo 0 1
    · have hv := (SharpPeriods.Legendre.oval_eq h (q.eval x)).2
      rw [mul_comm 4 (q.eval x), mul_assoc] at hv
      simp only [s, test, mem_ofPred_eq, hv]
    · simp only [s, test, mem_ofPred_eq, h, false_and]
  rw [he]
  exact example107 p q P hp hq hP

/-- info: 'LegendreBound.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms upper

/-- info: 'LegendreBound.constant_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constant_bound

/-- info: 'LegendreBound.example107' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms example107

/-- info: 'LegendreBound.period107' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms period107

end LegendreBound
