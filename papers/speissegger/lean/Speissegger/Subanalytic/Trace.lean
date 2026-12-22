module

public import Speissegger.Subanalytic.Dominance
public import Speissegger.Prepare.Tails
public import Speissegger.Prepare.Trace

@[expose] public section

/-!
# Analytic functions of two separated monomials

Noetherianity reduces Taylor expansion to finitely many terms.
In a variable of nonzero weight these have distinct weights.
Two variables with base product are handled by quadratic division.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace Speissegger.Subanalytic.Gap

variable {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {p : Place X} {K : Algebra p} {w : X → ℝ}
  (h : Gap K w) {b : X → E} {a : E}

theorem one_variable {s : X → ℝ} {r : ℚ}
    (hb : K.Maps b) (ht : Tendsto b p.l (𝓝 a))
    (hs : Carries h s r) (hr : r ≠ 0) (hz : Tendsto s p.l (𝓝 0))
    {F : E × ℝ → ℝ} (hF : AnalyticAt ℝ F (a,0)) :
    Graded h (fun x => F (b x,s x)) := by
  obtain ⟨T⟩ := Prepare.finiteTaylor hF
  let W := fun (i : Fin T.n) (z : E × ℝ) => 1 + z.2^(T.n-i.val) * T.tail i z
  have hW (i : Fin T.n) : AnalyticAt ℝ (W i) (a,0) :=
    analyticAt_const.add ((analyticAt_snd.pow _).mul (T.analytic i))
  have h₀ (i : Fin T.n) : W i (a,0) ≠ 0 := by
    simp [W,show T.n-i.val ≠ 0 by omega]
  let q := fun i : Fin T.n => r * (i.val:ℚ)
  have hq : Function.Injective q := by
    intro i j hij
    have he : (i.val:ℚ) = j.val := mul_left_cancel₀ hr hij
    exact Fin.ext (Nat.cast_injective he)
  let v := fun (i : Fin T.n) x =>
    T.coeff (b x) i * (s x^i.val + s x^T.n * T.tail i (b x,s x))
  have hu := (Profiled.maps (w := w) hb ht).pair (hs.profile (hz.mono_left p.le))
  have hv (i : Fin T.n) : Carries h (v i) (q i) := by
    have hc := K.component (K.maps_analytic hb ht T.coeffAnalytic) i
    refine (((hs.pow i.val).mul_unit (hu.comp (hW i)) (h₀ i)).mul_base hc).congr ?_
    apply Filter.Eventually.of_forall
    intro x
    have he : s x^i.val * s x^(T.n-i.val) = s x^T.n := by
      rw [← pow_add,Nat.add_sub_of_le i.isLt.le]
    dsimp only [Pi.mul_apply,Function.comp_apply,W,v]
    rw [← he]
    ring
  refine (Graded.sum_distinct hq hv Finset.univ).congr ?_
  exact ((ht.prodMk_nhds hz).eventually T.identity).mono fun x hx => hx.symm

theorem two_variable {z v c : X → ℝ} {r s : ℚ} (hb : K.Maps b) (ht : Tendsto b p.l (𝓝 a))
    (hz : Carries h z r) (hv : Carries h v s) (hr : r ≠ 0) (hs : s ≠ 0) (hrs : r ≠ s)
    (hz' : Tendsto z p.l (𝓝 0)) (hv' : Tendsto v p.l (𝓝 0))
    (hc : K.mem c) (he : z * v =ᶠ[p.l] c) {f : E × (ℝ × ℝ) → ℝ}
    (hf : AnalyticAt ℝ f (a,(0,0))) :
    Graded h (fun x => f (b x,(z x,v x))) := by
  obtain ⟨A,B,hA,hB,hAB⟩ := Prepare.quadratic_trace hf
  have hc' : Tendsto c p.l (𝓝 0) := by simpa using (hz'.mul hv').congr' he
  have hy : Tendsto (fun x => z x+v x) p.l (𝓝 0) := by
    simpa only [zero_add] using hz'.add hv'
  let y : X → (E × ℝ) × ℝ := fun t => ((b t,c t),z t+v t)
  have H {F : (E × ℝ) × ℝ → ℝ} (hF : AnalyticAt ℝ F ((a,0),0)) :
      Graded h (F ∘ y) := by
    have hb' := K.maps_pair hb (K.maps_real hc)
    rcases hz.add_distinct hv hrs with H | H
    · exact h.one_variable hb' (ht.prodMk_nhds hc') H hr hy hF
    exact h.one_variable hb' (ht.prodMk_nhds hc') H hs hy hF
  have hd : Graded h (z-v) := by
    rw [sub_eq_add_neg]
    rcases hz.add_distinct hv.neg hrs with H | H
    · exact H.graded
    exact H.graded
  let T := fun t => A (y t) + (z t+v t)*B (y t)/2
  let D := fun t => (z t-v t)*B (y t)/2
  have hT : Graded h T := H (F := fun x => A x + x.2*B x/2)
    (hA.add (analyticAt_snd.mul hB).div_const)
  have hD : Graded h D := (hd.mul (H hB)).div (Graded.const h 2)
  have hN : Graded h ((T+D)*(T-D)) := by
    have hu := H (F := fun x => A x ^ 2 + x.2 * A x * B x + x.1.2 * B x ^ 2)
      (((hA.pow 2).add ((analyticAt_snd.mul hA).mul hB)).add
        ((analyticAt_snd.comp analyticAt_fst).mul (hB.pow 2)))
    refine hu.congr ?_
    filter_upwards [he] with x he
    dsimp only [Function.comp_def,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,T,D,y]
    change z x * v x = c x at he
    rw [← he]
    ring
  refine (hT.add_of_norm hD hN).congr ?_
  filter_upwards [he,(ht.prodMk_nhds (hz'.prodMk_nhds hv')).eventually hAB] with x he hh
  change z x * v x = c x at he
  rw [he] at hh
  rw [hh]
  dsimp only [T,D,y,Pi.add_apply]
  ring

end Speissegger.Subanalytic.Gap
