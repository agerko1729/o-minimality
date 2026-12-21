import PeriodTheorem11
import PeriodConverse.Equivalent
import PeriodPsi

/-!
# Proposition 2.3 in the filtration of Theorem 1.1

An analytic expression gives a cost in Ψ. To retain that cost in the
geometric period structure, also prove definability in that structure.
Here the semialgebraic integral criterion supplies that step.
-/

noncomputable section

namespace SharpPeriods.Review

open Set MeasureTheory

/-- The test with p = X and q = 1 has a positive value over every interior parameter. -/
theorem legendre_positive {v : ℝ} (hv : v ∈ Ioo 0 1) :
    0 < 4 * Legendre.K v ∧
    ![v, 4 * Legendre.K v] ∈ Legendre.graph Polynomial.X 1 := by
  refine ⟨mul_pos (by norm_num) (Legendre.K_pos hv.2), ?_⟩
  change Polynomial.X.eval v ∈ Ioo 0 1 ∧
    4 * Legendre.K v = Legendre.oval (Polynomial.X.eval v) ((1 : Polynomial ℝ).eval v)
  rw [Polynomial.eval_X, Polynomial.eval_one, (Legendre.oval_eq hv 1).2, mul_one]
  exact ⟨hv, rfl⟩

private abbrev segment : Set (Fin 1 → ℝ) := {x | x 0 ∈ Icc 0 1}

private def density (v a : ℝ) (x : Fin 1 → ℝ) :=
  4 * a * (1 / Real.sqrt ((1 - x 0 ^ 2) * (1 - v * x 0 ^ 2)))

/-- Identify the one-coordinate Lebesgue integral with the two-sheeted oval integral. -/
private theorem changeVariable {v : ℝ} (hv : v ∈ Ioo 0 1) (a : ℝ) :
    IntegrableOn (density v a) segment ∧
    (∫ x in segment, density v a x) = Legendre.oval v a := by
  let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm _
  have hs : e ⁻¹' segment = Icc (0 : ℝ) 1 := rfl
  constructor
  · apply (he.integrableOn_comp_preimage e.measurableEmbedding).mp
    rw [hs, ← intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact (Legendre.angular hv.2).1.const_mul (4 * a)
  · have hm : MeasurableSet segment := measurableSet_Icc.preimage (measurable_pi_apply 0)
    rw [← (he.restrict_preimage hm).integral_comp e.measurableEmbedding (density v a),
      hs, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      (Legendre.oval_eq hv a).2]
    change (∫ x in (0 : ℝ)..1, (4*a) * (1 / Real.sqrt ((1-x^2)*(1-v*x^2)))) = _
    rw [intervalIntegral.integral_const_mul, Legendre.K]

open Stokes.Description Converse

private theorem polynomial {n : ℕ} (p : Polynomial ℝ) (i : Fin n) :
    Poly (fun z : Fin n → ℝ => p.eval (z i)) :=
  ⟨_, p.toMvPolynomial i, le_rfl, fun z => MvPolynomial.eval_toMvPolynomial z i p⟩

/-- The density is semialgebraic, including the endpoint, where Lean
assigns zero to the reciprocal of zero. -/
private theorem signs (p q : Polynomial ℝ) :
    ∃ d, Volumes.Signs (Volumes.familyGraph (fun _ : Fin 1 → ℝ => segment)
      (fun t x => density (p.eval (t 0)) (q.eval (t 0)) x)) d := by
  have hu := Poly.var (1 : Fin 3)
  have hu₂ : Poly (fun z : Fin 3 → ℝ => z 1 ^ 2) := by
    simpa only [pow_two] using hu.mul hu
  have hb := ((Poly.const 0).le hu).both (hu.le (Poly.const 1))
  have hv := polynomial p (0 : Fin 3)
  have ha := polynomial q (0 : Fin 3)
  have hh := ((Poly.const 1).sub hu₂).mul ((Poly.const 1).sub (hv.mul hu₂))
  have hw := (Scalar.poly ((Poly.const 4).mul ha)).mul
    ((Scalar.const 1).div (Scalar.poly hh).sqrt)
  exact hb.both (hw (Volumes.Copy.refl 3) (Poly.var 2))

/-- No membership in the geometric expansion is assumed. Integrate
the semialgebraic density, then restore the strict parameter guard. -/
private theorem legendre_definable {L : SharpLN.Filtration.Assignment} (hL : Integrals L)
    (p q : Polynomial ℝ) : Def L (Legendre.graph p q) := by
  let A := fun _ : Fin 1 → ℝ => segment
  let w := fun (t : Fin 1 → ℝ) => density (p.eval (t 0)) (q.eval (t 0))
  obtain ⟨d, hd⟩ := signs p q
  have hg := (hL 1 1 d A w hd).1
  let U := {z : Fin 2 → ℝ | p.eval (z 0) ∈ Ioo 0 1}
  have hU : Def L U := by
    have hp := polynomial p (0 : Fin 2)
    have ht := ((hp.le (Poly.const 0)).neg).both (((Poly.const 1).le hp).neg)
    have h : Described (fun z : Fin 2 → ℝ => p.eval (z 0) ∈ Ioo 0 1) :=
      ht.of_iff (by intro z; simp only [not_le, mem_Ioo])
    exact Def.signs L h.choose_spec
  have he : Legendre.graph p q =
      U ∩ Volumes.graph (Volumes.convergence A w) (Volumes.value A w) := by
    ext x
    change (_ ∧ x 1 = Legendre.oval (p.eval (x 0)) (q.eval (x 0))) ↔
      (_ ∧ IntegrableOn (density (p.eval (x 0)) (q.eval (x 0))) segment ∧
        x 1 = ∫ u in segment, density (p.eval (x 0)) (q.eval (x 0)) u)
    constructor
    · rintro ⟨hv, he⟩
      obtain ⟨hi, hi'⟩ := changeVariable hv (q.eval (x 0))
      exact ⟨hv, hi, he.trans hi'.symm⟩
    · rintro ⟨hv, _, he⟩
      exact ⟨hv, he.trans (changeVariable hv (q.eval (x 0))).2⟩
  rw [he]
  exact hU.inter hg

/-- Retain the cost in every geometric sharp filtration satisfying the
compatibility and exhaustiveness requirements of `Common.Sharp`. -/
theorem legendre_in_sharp {B : SharpLN.Filtration.Assignment} {G : ℕ → ℕ}
    (hs : Common.Sharp Rper B G) {d : ℕ} (hd : 1 ≤ d)
    (p q : Polynomial ℝ) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    Boxes.Psi 2 (Legendre.graph p q) 11 (4 * d + 8) ∧
    B 2 (Legendre.graph p q) 11 (4 * d + 8) := by
  have hψ := Boxes.legendre_cost (Legendre.graph_cost hd p q hp hq)
  have hL := (GeometricLanguage.verified.integrals Rper).mp (fun _ _ h => h)
  have hR := Common.restricted_of_psi (legendre_definable hL p q) hψ (by omega)
  exact ⟨hψ, hs.structureTheorem.keep _ _ _ _ (.atom hR)⟩

/-- The full theorem, including all the simultaneous estimates, and
the small Legendre charge for any choice of its filtration. -/
theorem geometric_legendre :
    Theorem11 ∧ ∀ B G, Common.Sharp Rper B G →
      ∀ d : ℕ, 1 ≤ d → ∀ p q : Polynomial ℝ, p.natDegree ≤ d → q.natDegree ≤ d →
        Boxes.Psi 2 (Legendre.graph p q) 11 (4 * d + 8) ∧
        B 2 (Legendre.graph p q) 11 (4 * d + 8) :=
  ⟨theorem11, fun _ _ hs _ hd p q hp hq => legendre_in_sharp hs hd p q hp hq⟩

/-- The test is on the real period, including its strict parameter guard. -/
def ovalZeros (p q : Polynomial ℝ) (P : MvPolynomial (Fin 2) ℝ) : Set (Fin 1 → ℝ) :=
  {t | p.eval (t 0) ∈ Ioo 0 1 ∧
    MvPolynomial.eval ![t 0, 4 * q.eval (t 0) * Legendre.K (p.eval (t 0))] P = 0}

open SharpLN.Filtration

private theorem zeros_eq (p q : Polynomial ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    ovalZeros p q P = Fin.init '' (Legendre.graph p q ∩ zeros P) := by
  ext t
  constructor
  · rintro ⟨hv, hz⟩
    let y := 4 * q.eval (t 0) * Legendre.K (p.eval (t 0))
    refine ⟨![t 0, y], ⟨⟨hv, (Legendre.oval_eq hv _).2.symm⟩, hz⟩, ?_⟩
    funext i
    fin_cases i
    rfl
  · rintro ⟨x, ⟨⟨hv, hy⟩, hz⟩, rfl⟩
    refine ⟨hv, ?_⟩
    have he : ![x 0, 4 * q.eval (x 0) * Legendre.K (p.eval (x 0))] = x := by
      funext i
      fin_cases i
      · rfl
      · exact (hy.trans (Legendre.oval_eq hv _).2).symm
    change MvPolynomial.eval ![x 0, 4 * q.eval (x 0) * Legendre.K (p.eval (x 0))] P = 0
    rw [he]
    exact hz

private theorem zeros_cost {B : Assignment} {d r : ℕ} {p q : Polynomial ℝ}
    (h : B 2 (Legendre.graph p q) 11 (4 * d + 8))
    (P : MvPolynomial (Fin 2) ℝ) (hP : P.totalDegree ≤ r) :
    Cost B 1 (ovalZeros p q P) 11 (4 * d + r + 8) := by
  rw [zeros_eq]
  exact ((Cost.atom h).inter (Cost.poly P)).project.enlarge (by decide) (by omega)

/-- One exponent works simultaneously for all polynomial substitutions, weights and tests.
The zero set may have intervals as components. -/
theorem legendre_zero_bound :
    ∃ e : ℕ, ∀ (d r : ℕ), 1 ≤ d → ∀ p q : Polynomial ℝ, p.natDegree ≤ d → q.natDegree ≤ d →
      ∀ P : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ r →
        b₀ (ovalZeros p q P) ≤ (↑((4 * d + r + 10) ^ e) : ℕ∞) := by
  obtain ⟨B, G, hs, _⟩ := theorem11.1
  refine ⟨G 11, ?_⟩
  intro d r hd p q hp hq P hP
  have hc := zeros_cost (legendre_in_sharp hs hd p q hp hq).2 P hP
  exact hs.structureTheorem.components 1 _ 11 (4 * d + r + 8) (hs.structureTheorem.closed _ _ _ _ hc)

#print axioms geometric_legendre
#print axioms legendre_zero_bound

end SharpPeriods.Review
