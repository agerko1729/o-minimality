module

public import Speissegger.Profiles.Monomials

@[expose] public section

/-!
# A two-variable analytic presentation of a bounded tuple

The input and output monomials of a complete scheme have finite
limits. Each with nonzero exponent has limit zero. Put the two
lists together, then use a common rational step. Summing suitably
rooted coefficient moduli gives a scale on each side. This leaves
bounded parameter coefficients and two small monomials, whose
product is constant in the horizontal coordinate. The original
expressions are analytic in these data near their limits.
-/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Profiles

variable {α ι : Type} [Fintype ι]

theorem present (U : Generic α) {f : Line α → ι → ℝ} {f₀ : ι → ℝ}
    (h : ∀ i, RealExpr U (fun t => f t i)) (hl : Tendsto f U.line (𝓝 f₀)) :
    Nonempty (Presentation U f f₀) := by
  classical
  let q := fun (i : ι) (t : Line α) => (f t i:ℂ)
  have hq : ∀ i, Controlled U (q i) := fun i => (h i).expr.control
  obtain ⟨C,_,S,hs⟩ := Scheme.complete hq (fun _ => 0)
  have hv (i) : Tendsto (q i) U.line (𝓝 (f₀ i:ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_pi_nhds.mp hl i)
  let K := S.J ⊕ ι
  let term : K → Base.Term α := Sum.elim S.input S.output
  let point : K → ℂ := Sum.elim S.point (fun i => (f₀ i:ℂ)/S.shape S.point i)
  have ht (j : K) : Tendsto (C.value (term j)) U.line (𝓝 (point j)) := by
    cases j with
    | inl j => exact S.converges j
    | inr i => exact S.output_limit (hv i)
  have hz (j : K) (hn : (term j).weight ≠ 0) : point j = 0 := by
    cases j with
    | inl j => exact hs.1 j hn
    | inr i => exact hs.2 i hn _ (ht (.inr i))
  obtain ⟨s,hs,k,hk⟩ := common_step (fun j => (term j).weight)
  let P : Powers C K := ⟨term,point,ht,hz,s,hs,k,fun i => (hk i).1,fun i => (hk i).2⟩
  let input := fun (z : K → ℂ) (j : S.J) => z (.inl j)
  let g := fun (z : K → ℂ) (i : ι) => (z (.inr i) * S.shape (input z) i).re
  have hi : AnalyticAt ℝ input point :=
    AnalyticAt.pi fun j => (ContinuousLinearMap.proj (Sum.inl j : K) : (K → ℂ) →L[ℝ] ℂ).analyticAt _
  have ha : AnalyticAt ℝ g point := by
    apply AnalyticAt.pi
    intro i
    exact (Complex.reCLM.analyticAt _).comp
      (((ContinuousLinearMap.proj (Sum.inr i : K) : (K → ℂ) →L[ℝ] ℂ).analyticAt _).mul
      ((analyticAt_pi_iff.mp S.analytic i).comp_of_eq hi rfl))
  have h₀ : g point = f₀ := by
    funext i
    change ((f₀ i:ℂ) / S.shape S.point i * S.shape S.point i).re = _
    rw [div_mul_cancel₀ _ (S.margin i),Complex.ofReal_re]
  refine P.present ha h₀ ?_
  filter_upwards [S.formula] with t ht
  funext i
  exact congrArg Complex.re (ht i)

end Speissegger.Profiles
