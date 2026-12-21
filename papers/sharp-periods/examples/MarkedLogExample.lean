import PeriodTheorem11
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A marked multiplicative group

The straight path from 1 to t with form dz/z and endpoint correction z
has real value log t − (t − 1). This file checks the real integral
presentation, its syntax and guard and its graph cost. The geometric
identification of the path class is given in the paper.
-/

noncomputable section
namespace SharpPeriods.Example

open Set MeasureTheory MvPolynomial SharpLN.Filtration Boxes

def correctedLog : Set (Fin 2 → ℝ) :=
  {z | 1 < z 0 ∧ z 0 < 2 ∧ z 1 = Real.log (z 0) - (z 0 - 1)}

private def segment (c : Fin 1 → ℝ) := {x : Fin 1 → ℝ | x 0 ∈ Icc 1 (c 0)}
private def density (_ x : Fin 1 → ℝ) := (x 0)⁻¹ - 1

private theorem evaluate (c : Fin 1 → ℝ) (hc : 1 < c 0) :
    c ∈ Volumes.convergence segment density ∧
    Volumes.value segment density c = Real.log (c 0) - (c 0 - 1) := by
  let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm _
  have hs : e ⁻¹' segment c = Icc 1 (c 0) := rfl
  have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 1 (c 0) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hc.le]
    exact continuousOn_id.inv₀ (fun x hx => ne_of_gt (zero_lt_one.trans_le hx.1))
  constructor
  · apply (he.integrableOn_comp_preimage e.measurableEmbedding).mp
    rw [hs, ← intervalIntegrable_iff_integrableOn_Icc_of_le hc.le]
    exact hi.sub intervalIntegrable_const
  · have hm : MeasurableSet (segment c) := measurableSet_Icc.preimage (measurable_pi_apply 0)
    unfold Volumes.value
    rw [← (he.restrict_preimage hm).integral_comp e.measurableEmbedding (density c),
      hs, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc.le]
    change (∫ x : ℝ in 1..c 0, x⁻¹ - 1) = _
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
      integral_one, integral_inv_of_pos zero_lt_one
      (zero_lt_one.trans hc), div_one]

private theorem mem_template (z : Fin 3 → ℝ) :
    z ∈ Volumes.familyGraph segment density ↔
      ¬ 0 < 1 - z 1 ∧ ¬ 0 < z 1 - z 0 ∧ (z 2 + 1)*z 1 - 1 = 0 := by
  change ((1 ≤ z 1 ∧ z 1 ≤ z 0) ∧ z 2 = (z 1)⁻¹ - 1) ↔ _
  simp only [not_lt, sub_nonpos, and_assoc, sub_eq_zero, eq_sub_iff_add_eq]
  by_cases h : 1 ≤ z 1
  · have hz := ne_of_gt (zero_lt_one.trans_le h)
    rw [← one_div, eq_div_iff hz]
  · simp only [h, false_and]

private theorem card_le_three {α : Type} [DecidableEq α] (x y z : α) :
    ({x,y,z} : Finset α).card ≤ 3 := by
  have h := Finset.card_insert_le x {y,z}
  have k := Finset.card_insert_le y {z}
  simp only [Finset.card_singleton] at k
  omega

private theorem template_bound : TemplateBound (Volumes.familyGraph segment density) 7 := by
  classical
  let lo : PolynomialTree 3 := .sub (.const 1) (.var 1)
  let hi : PolynomialTree 3 := .sub (.var 1) (.var 0)
  let eqn : PolynomialTree 3 := .sub (.mul (.add (.var 2) (.const 1)) (.var 1)) (.const 1)
  refine ⟨{lo.poly, hi.poly, eqn.poly}, (card_le_three ..).trans (by decide), ?_, ?_⟩
  · intro x y h
    have h₁ := (h lo.poly (by simp)).1
    have h₂ := (h hi.poly (by simp)).1
    have h₃ := (h eqn.poly (by simp)).2
    simp only [lo, hi, eqn, PolynomialTree.poly, eval_sub, eval_add, eval_mul, eval_C,
      eval_X] at h₁ h₂ h₃
    rw [mem_template, mem_template, h₁, h₂, h₃]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨lo, by decide, by decide, rfl⟩
    · exact ⟨hi, by decide, by decide, rfl⟩
    · exact ⟨eqn, by decide, by decide, rfl⟩

private def domain : Set (Fin 2 → ℝ) :=
  {z | 1 < z 0 ∧ z 0 < 2 ∧ z 0 = z 1}

private def cuts : Finset (MvPolynomial (Fin 2) ℝ) := by
  classical
  exact {X 0 - C 1, C 2 - X 0, X 0 - X 1}

private theorem invariant : Invariant cuts domain := by
  classical
  intro x y h
  have h₁ := (h (X 0 - C 1) (by simp [cuts])).1
  have h₂ := (h (C 2 - X 0) (by simp [cuts])).1
  have h₃ := (h (X 0 - X 1) (by simp [cuts])).2
  simp only [eval_sub, eval_C, eval_X, sub_pos, sub_eq_zero] at h₁ h₂ h₃
  simp only [domain, mem_ofPred_eq, h₁, h₂, h₃]

private theorem budget : testBudget cuts ≤ 7 := by
  classical
  have hc : cuts.card ≤ 3 := card_le_three ..
  have hd (p : MvPolynomial (Fin 2) ℝ) (hp : p ∈ cuts) : p.totalDegree ≤ 1 := by
    simp only [cuts, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> exact (totalDegree_sub _ _).trans (by simp)
  have h : (∑ p ∈ cuts, (1 + p.totalDegree)) ≤ ∑ _p ∈ cuts, 2 :=
    Finset.sum_le_sum (fun p hp => Nat.add_le_add_left (hd p hp) 1)
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at h
  exact (Nat.add_le_add_left h 1).trans (by omega)

private theorem identify :
    branchGraph (b := 1) (a := 1) (m := 1)
      (domain ∩ suffix ⁻¹' Volumes.convergence segment density)
      (fun z v => v = fun _ => Volumes.value segment density (suffix z)) = correctedLog := by
  ext z
  constructor
  · rintro ⟨c,⟨⟨h₁,h₂,he⟩,_⟩,hv⟩
    change 1 < z 0 at h₁
    change z 0 < 2 at h₂
    change z 0 = c 0 at he
    rw [suffix_append] at hv
    refine ⟨h₁, h₂, ?_⟩
    have hy := congrFun hv 0
    change z 1 = Volumes.value segment density c at hy
    rw [hy, he, (evaluate c (he ▸ h₁)).2]
  · rintro ⟨h₁,h₂,hv⟩
    let c : Fin 1 → ℝ := fun _ => z 0
    have h := evaluate c h₁
    refine ⟨c, ⟨⟨h₁,h₂,rfl⟩,?_⟩, ?_⟩
    · simpa only [mem_preimage,suffix_append] using h.1
    · simp only [suffix_append]
      funext i
      fin_cases i
      exact hv.trans h.2.symm

attribute [local irreducible] Counts.upper

/-- The scalar graph in the same filtration as the general period estimates. -/
def MarkedLog : Prop :=
    ∃ B G, Common.Sharp Rper B G ∧ Realized.Results B G (Counts.upper 630) ∧
      B 2 correctedLog (Counts.upper 630 7) 7

theorem marked_log : MarkedLog := by
  obtain ⟨B,G,hs,_,h,_⟩ := theorem11.1
  refine ⟨B, G, hs, h, ?_⟩
  have hh := h.1.1.2.1 7 1 1 1 domain cuts invariant (by decide) (by decide)
    segment density template_bound
  have hg := hh.2.2.1
  rw [identify] at hg
  exact hs.structureTheorem.closed _ _ _ _ ((Cost.atom hg).enlarge le_rfl budget)

/-- Project away the value after imposing the polynomial relation.
The strict parameter guard is included in the graph. -/
def correctedLogZeros (P : MvPolynomial (Fin 2) ℝ) : Set (Fin 1 → ℝ) :=
  Fin.init '' (correctedLog ∩ zeros P)

def MarkedLogZeros : Prop :=
    ∃ e : ℕ, ∀ (r : ℕ) (P : MvPolynomial (Fin 2) ℝ), P.totalDegree ≤ r →
      b₀ (correctedLogZeros P) ≤ (↑((r + 9) ^ e) : ℕ∞)

theorem marked_log_zeros : MarkedLogZeros := by
  obtain ⟨B, G, hs, _, h⟩ := marked_log
  refine ⟨G (Counts.upper 630 7), ?_⟩
  intro r P hP
  have hf := hs.structureTheorem.arity _ _ _ _ h
  have hc : Cost B 1 (correctedLogZeros P) (Counts.upper 630 7) (r+7) :=
    ((Cost.atom h).inter (Cost.poly P)).project.enlarge (by omega) (by omega)
  exact hs.structureTheorem.components _ _ _ _ (hs.structureTheorem.closed _ _ _ _ hc)

#print axioms marked_log
#print axioms marked_log_zeros
end SharpPeriods.Example
