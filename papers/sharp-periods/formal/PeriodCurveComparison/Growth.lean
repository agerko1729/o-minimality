module

public import PeriodCurveComparison.Equations
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Meromorphic.Basic

@[expose] public section

/-!
# An entire function meromorphic at infinity is a polynomial
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

theorem inv_limit : Tendsto (Inv.inv : ℂ → ℂ) (cocompact ℂ) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨Metric.cobounded_eq_cocompact (α := ℂ) ▸ tendsto_inv₀_cobounded, ?_⟩
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
  exact inv_ne_zero hz

theorem polynomial_of_limit (n : ℕ) (f : ℂ → ℂ) (c : ℂ) (h : Differentiable ℂ f)
    (he : Tendsto (fun z : ℂ => z^n * f z⁻¹) (𝓝[≠] 0) (𝓝 c)) :
    ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z := by
  induction n generalizing f with
  | zero =>
    have ht : Tendsto f (cocompact ℂ) (𝓝 c) := by simpa [Function.comp_def] using he.comp inv_limit
    exact ⟨.C c,fun z => by simpa using h.apply_eq_of_tendsto_cocompact z ht⟩
  | succ n ih =>
    let g := dslope f 0
    have hg : Differentiable ℂ g := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope univ_mem).mpr h.differentiableOn)
    have e (z : ℂ) : z * g z = f z - f 0 := by simpa [g] using sub_smul_dslope f 0 z
    have ht : Tendsto (fun z : ℂ => z^(n+1) * f 0) (𝓝[≠] 0) (𝓝 0) := by
      have H : Continuous (fun z : ℂ => z^(n+1) * f 0) := by fun_prop
      simpa using (H.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have hi : Tendsto (fun z : ℂ => z^n * g z⁻¹) (𝓝[≠] 0) (𝓝 c) := by
      rw [← sub_zero c]
      apply (he.sub ht).congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [← mul_sub,← e,pow_succ]
      simp [mul_assoc,show z ≠ 0 from hz]
    obtain ⟨p,hp⟩ := ih g hg hi
    refine ⟨.X * p + .C (f 0),fun z => ?_⟩
    simp [← hp,e]

theorem entire_polynomial {f : ℂ → ℂ} (h : Differentiable ℂ f)
    (hf : MeromorphicAt (fun z : ℂ => f z⁻¹) 0) :
    ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z := by
  obtain ⟨n,hn⟩ := hf
  simp only [sub_zero,smul_eq_mul] at hn
  exact polynomial_of_limit n f _ h (hn.continuousAt.mono_left nhdsWithin_le_nhds)

end SharpPeriods.CurveComparison
