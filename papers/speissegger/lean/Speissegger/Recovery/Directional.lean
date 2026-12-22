module

public import DulacOmin.FamiliesDerivatives

@[expose] public section

/-!
# Derivatives of definable families

We only require differentiability in the phase variable at the
chosen point. No regularity in the parameter is assumed.
-/

noncomputable section
open Set Filter Topology Hilbert16 Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Recovery

set_option autoImplicit false

variable {A E Q : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {L : Set Atom}

theorem directional_definable {F : A × E → ℝ} {a : Q → A} {z v : Q → E}
    (hF : DefMap L univ F) (ha : DefMap L univ a) (hz : DefMap L univ z)
    (hv : DefMap L univ v) (hd : ∀ q, DifferentiableAt ℝ (fun x => F (a q,x)) (z q)) :
    DefMap L univ (fun q => fderiv ℝ (fun x => F (a q,x)) (z q) (v q)) := by
  let X := ((Q × ℝ) × ℝ) × ℝ
  let k := DefMap.var (T := L) (X := X)
  let q := k.fst.fst.fst
  have hs := hF.graph.slope_test ((q.map ha).pair (q.map hz))
    ((DefMap.const (0 : A)).pair (q.map hv)) k.fst.fst.snd k.fst.snd k.snd
  have he (q : Q) (b ε t : ℝ) :
      slopeTest (graphOn univ F) (a q,z q) (0,v q) b ε t ↔
        slopeTest (graphOn univ (fun x => F (a q,x))) (z q) (v q) b ε t := by
    have heq : (a q,z q) + t • ((0,v q) : A × E) = (a q,z q + t • v q) := by
      exact Prod.ext (by simp) rfl
    simp only [slopeTest,heq,DulacOmin.graphOn,mem_ofPred_eq,mem_univ,true_and]
  have ht : Definable L {w : Q × ℝ | ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ),
      slopeTest (graphOn univ F) (a w.1,z w.1) (0,v w.1) w.2 ε t} :=
    hs.eventuallyPos.eventuallyPos
  have hgraph : graphOn univ (fun q => fderiv ℝ (fun x => F (a q,x)) (z q) (v q)) =
      {w : Q × ℝ | ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ),
        slopeTest (graphOn univ F) (a w.1,z w.1) (0,v w.1) w.2 ε t} := by
    ext ⟨q,b⟩
    simp only [mem_ofPred_eq,he]
    simp only [DulacOmin.graphOn,mem_ofPred_eq,mem_univ,true_and]
    simpa only [mem_univ,true_and] using
      (slopeTest_iff isOpen_univ (mem_univ _) (hd q) (v q) b).symm
  rw [DefMap,hgraph]
  exact ht

/-- Division in this formula takes the value zero when the denominator vanishes. -/
theorem totalQuotient_definable {f g : Q → ℝ} (hf : DefMap L univ f) (hg : DefMap L univ g) :
    DefMap L univ (fun q => f q / g q) := by
  let p := DefMap.var (T := L) (X := Q × ℝ)
  have hd := ((p.snd.smul (p.fst.map hg)).sub (p.fst.map hf)).test .origin
  have hz := (p.fst.map hg).test .origin
  have he : graphOn univ (fun q => f q / g q) =
      {p : Q × ℝ | g p.1 ≠ 0 ∧ p.2*g p.1-f p.1 = 0} ∪
      {p : Q × ℝ | g p.1 = 0 ∧ p.2 = 0} := by
    ext ⟨q,b⟩
    simp only [DulacOmin.graphOn,mem_union,mem_ofPred_eq,mem_univ,true_and,sub_eq_zero]
    by_cases h : g q = 0
    · simp [h,eq_comm]
    simp only [h,ne_eq,not_false_eq_true,true_and,false_and,or_false]
    rw [eq_comm,eq_div_iff h]
  rw [DefMap,he]
  exact (hz.compl.inter hd).union (hz.inter (p.snd.test .origin))

end Speissegger.Recovery
