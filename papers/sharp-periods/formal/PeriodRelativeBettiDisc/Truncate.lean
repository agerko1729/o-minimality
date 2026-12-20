module

public import PeriodCurveTest.ArcField
public import PeriodApparentMeromorphic.Germs

@[expose] public section

/-!
# Approximation to arbitrary order by elements of the rational function field
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open CurveTest CurveTest.DiscGerm Set Filter Function Polynomial IntermediateField
open scoped Classical Topology DiscGerm

theorem variable_mem : DiscGerm.inc DiscGerm.X ∈ ground := subset_adjoin ℂ _ (mem_singleton _)

theorem truncate {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    ∃ p ∈ ground, ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧ Rep p (fun z => f z + z^n * b z) := by
  induction n generalizing f with
  | zero => exact ⟨0,ground.zero_mem,-f,hf.neg,Rep.zero.congr (.of_forall fun z => by simp)⟩
  | succ n ih =>
    obtain ⟨p,hp,b,hb,he⟩ := ih (ApparentMeromorphic.dslope_analytic hf)
    refine ⟨DiscGerm.inc (HolomorphicGerm.constant (f 0)) + DiscGerm.inc DiscGerm.X * p,?_,b,hb,?_⟩
    · rw [← DiscGerm.scalar]
      exact ground.add_mem (ground.algebraMap_mem _) (ground.mul_mem variable_mem hp)
    apply ((Rep.const _).add (Rep.parameter.mul he)).congr
    refine .of_forall fun z => ?_
    have h : z * dslope f 0 z = f z - f 0 := by simpa only [sub_zero,smul_eq_mul] using sub_smul_dslope f 0 z
    dsimp only
    rw [mul_add,h,pow_succ']
    ring

theorem approximate {f : ℂ → ℂ} (hf : MeromorphicAt f 0) (n : ℕ) :
    ∃ p ∈ ground, ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧ b 0 = 0 ∧ Rep p (fun z => f z + z^n * b z) := by
  obtain ⟨l,hl⟩ := hf
  simp only [sub_zero,smul_eq_mul] at hl
  obtain ⟨p,hp,b,hb,he⟩ := truncate hl (l+(n+1))
  refine ⟨p / DiscGerm.inc DiscGerm.X^l, ground.div_mem hp (pow_mem variable_mem l),
    fun z => z * b z,analyticAt_id.fun_mul hb,zero_mul _,?_⟩
  have h : DiscGerm.inc DiscGerm.X ≠ 0 := by
    rw [← map_zero DiscGerm.inc]
    exact (IsFractionRing.injective O K).ne prime.ne_zero
  apply (he.div (Rep.parameter.pow l) (pow_ne_zero l h)).congr
  filter_upwards [self_mem_nhdsWithin] with z hz
  change (z^l * f z + z^(l+(n+1))*b z)/z^l = _
  rw [div_eq_iff (pow_ne_zero _ hz),pow_add,pow_succ]
  ring

theorem algebraic {x : K} {f : ℂ → ℂ} (hx : Rep x f) (ha : IsIntegral ground x) :
    ∃ p : Polynomial (Polynomial ℂ), p ≠ 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), p.eval₂ (evalRingHom z) (f z) = 0 := by
  let y := DiscGerm.inc DiscGerm.X
  let A := Polynomial ℂ
  let F := ground
  let _ : Algebra A F := simpleAlgebra y
  let _ : Algebra A K := (aeval y).toRingHom.toAlgebra
  let _ : IsScalarTower A F K := IsScalarTower.of_algebraMap_eq (aeval_algHom_apply F.val (variableOf y))
  let _ : IsFractionRing A F := simple_fraction (transcendental prime.ne_zero prime.not_isUnit)
  have hc (a : ℂ) : Rep (algebraMap ℂ K a) (fun _ => a) := by rw [DiscGerm.scalar]; exact Rep.const a
  have hu (a : A) : Rep (algebraMap A K a) (fun z => evalRingHom z a) :=
    Rep.polynomial _ (fun _ => RingHom.id ℂ) hc Rep.parameter a
  obtain ⟨p,hp,he⟩ := (IsFractionRing.isAlgebraic_iff A F K).mpr ha.isAlgebraic
  exact ⟨p,hp,(Rep.polynomial (algebraMap A K) evalRingHom hu hx p).eq Rep.zero he⟩

end SharpPeriods.RelativeBetti.DiscMonodromy
