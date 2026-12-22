module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Piecewise

/-!
# A continuous logarithm cannot exist on an enclosing frontier

On the frontier of a bounded set containing a point a, the displacement
from a has no continuous logarithm. Indeed, if it had one, extend the
logarithm continuously and paste its exponential into the set. A global
logarithm of this nonvanishing modification would lift a large circle
with the same value at both ends of one revolution.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Complex
namespace Speissegger.Frontier

lemma branch {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : C(X,ℂ)) (h : ∀ x, f x ≠ 0) :
    ∃ g : C(X,ℂ), ∀ x, Complex.exp (g x) = f x := by
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  obtain ⟨g,⟨_,hg⟩,_⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
    (Complex.exp_log (h a)) h
  exact ⟨g,congrFun hg⟩

lemma no_log_circle (a : ℂ) (r : ℝ) (hr : 0 < r) (g : C(ℂ,ℂ))
    (h : ∀ z, dist z a = r → Complex.exp (g z) = z-a) : False := by
  let z := fun t : ℝ => a + (r:ℂ) * Complex.exp ((t:ℂ) * I)
  have hz (t : ℝ) : dist (z t) a = r := by
    simp [z,dist_eq_norm,Complex.norm_exp,abs_of_pos hr]
  let l := fun t : ℝ => g (z t) - (t:ℂ) * I
  have hc : Continuous l := by unfold l z; fun_prop
  have he (t : ℝ) : Complex.exp (l t) = r := by
    rw [show l t = g (z t) - (t:ℂ)*I from rfl,Complex.exp_sub,h _ (hz t)]
    simp [z,Complex.exp_ne_zero]
  have hi : l (2*Real.pi) = l 0 := isCoveringMap_exp.const_of_comp hc
    (fun t t' => Subtype.ext ((he t).trans (he t').symm)) _ _
  have hp : z (2*Real.pi) = z 0 := by simp [z,Complex.exp_two_pi_mul_I]
  dsimp only [l] at hi
  rw [hp] at hi
  have hh := congrArg Complex.im hi
  simp at hh

theorem no_log_frontier {U : Set ℂ} (hU : Bornology.IsBounded U) {a : ℂ} (ha : a ∈ U)
    (f : C(frontier U,ℂ)) (hf : ∀ z, Complex.exp (f z) = z.val-a) : False := by
  classical
  obtain ⟨F,hF⟩ := f.exists_restrict_eq isClosed_frontier
  have he (z) (h : z ∈ frontier U) : Complex.exp (F z) = z-a := by
    rw [show F z = f ⟨z,h⟩ from DFunLike.congr_fun hF ⟨z,h⟩]
    exact hf _
  let H := U.piecewise (fun z => Complex.exp (F z)) (fun z => z-a)
  have hc : Continuous H := Continuous.piecewise he
    (Complex.continuous_exp.comp F.continuous) (continuous_id.sub continuous_const)
  have hn (z : ℂ) : H z ≠ 0 := by
    by_cases hz : z ∈ U
    · simp [H,hz,Complex.exp_ne_zero]
    have hh : z ≠ a := fun h => hz (h.symm ▸ ha)
    simpa [H,hz] using sub_ne_zero.mpr hh
  obtain ⟨g,hg⟩ := branch ⟨H,hc⟩ hn
  obtain ⟨r,hr,hs⟩ := hU.subset_ball_lt 0 a
  refine no_log_circle a r hr g ?_
  intro z hz
  have hh : z ∉ U := fun h => (ne_of_lt (Metric.mem_ball.mp (hs h))) hz
  simpa [H,hh] using hg z

end Speissegger.Frontier
