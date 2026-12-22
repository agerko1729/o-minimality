module

public import Speissegger.Prepare.OneVariable
public import Speissegger.Prepare.Trace


@[expose] public section

/-!
# Factorization through the sum and product of the small arguments

Quadratic division makes the function affine in one argument.
The even part, the odd part, and the product with the conjugate
all factor by the one-variable result.
-/

noncomputable section
open Set Filter Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare

variable {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Generic α}

theorem two_variable {b : α → E} {q : E} {z w : RealAt α} {p : α → ℝ}
    (hb : Tendsto (fun t : Line α => b t.1) U.base (𝓝 q))
    (hz : RealExpr U z) (hw : RealExpr U w)
    (hz' : Tendsto z U.base (𝓝 0)) (hw' : Tendsto w U.base (𝓝 0))
    (hp : ∀ᶠ t in U.base, z t * w t = p t.1) {f : E × (ℝ × ℝ) → ℝ}
    (hf : AnalyticAt ℝ f (q,(0,0))) :
    Factor U (fun t => f (b t.1,(z t,w t))) := by
  obtain ⟨A,B,ha,hd,he⟩ := quadratic_trace hf
  let s : Line α → (E × ℝ) × ℝ := fun t => ((b t.1,p t.1),z t+w t)
  have hc : Tendsto (fun t : Line α => p t.1) U.base (𝓝 0) := by
    simpa using (hz'.mul hw').congr' hp
  have hv : Tendsto (fun t => z t+w t) U.line (𝓝 0) := by
    simpa only [zero_add] using (hz'.add hw').mono_left U.line_le
  have H {F : (E × ℝ) × ℝ → ℝ} (hF : AnalyticAt ℝ F ((q,0),0)) :
      Factor U (F ∘ s) :=
    one_variable (b := fun a => (b a,p a)) ((hb.prodMk_nhds hc).mono_left U.line_le)
      (hz.add hw) hv hF
  let T := fun t => A (s t) + (z t+w t)*B (s t)/2
  let D := fun t => (z t-w t)*B (s t)/2
  have hT : Factor U T := H (F := fun x => A x + x.2*B x/2)
    (ha.add (analyticAt_snd.mul hd).div_const)
  have hD : Factor U D := ((Factor.expr (hz.sub hw)).mul (H hd)).div (Factor.const U 2)
  have hN : Factor U ((T+D)*(T-D)) := by
    have h := H (F := fun x => A x ^ 2 + x.2 * A x * B x + x.1.2 * B x ^ 2)
      (((ha.pow 2).add ((analyticAt_snd.mul ha).mul hd)).add
        ((analyticAt_snd.comp analyticAt_fst).mul (hd.pow 2)))
    refine h.congr ?_
    filter_upwards [hp] with t h
    dsimp only [Function.comp_def,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,T,D,s]
    rw [← h]
    ring
  refine (hT.add_of_norm hD hN).congr ?_
  filter_upwards [hp,(hb.prodMk_nhds (hz'.prodMk_nhds hw')).eventually he] with t h k
  rw [h] at k
  rw [k]
  dsimp only [T,D,s,Pi.add_apply]
  ring

end Speissegger.Prepare
