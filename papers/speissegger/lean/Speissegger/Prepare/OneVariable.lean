module

public import Speissegger.Prepare.Factor
public import Speissegger.Prepare.Normalized

@[expose] public section

/-! # An analytic function of one algebraic expression and ordinary parameters -/

noncomputable section
open Set Filter Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare

variable {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Generic α}

theorem expr_pow {z : RealAt α} (hz : RealExpr U z) (n : ℕ) :
    RealExpr U (fun p => z p ^ n) := by
  induction n with
  | zero => simpa using RealExpr.const U 1
  | succ n ih => exact (ih.mul hz).congr (.of_forall fun _ => (pow_succ ..).symm)

theorem expr_sum {ι : Type} (s : Finset ι) {v : ι → RealAt α}
    (hv : ∀ i ∈ s, RealExpr U (v i)) : RealExpr U (fun p => ∑ i ∈ s, v i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RealExpr.const U 0
  | @insert i t hi ih =>
    have ht := (hv i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hv j (Finset.mem_insert_of_mem hj))
    exact ht.congr (.of_forall fun x => (Finset.sum_insert (f := fun j => v j x) hi).symm)

theorem one_variable_nonzero {b : α → E} {q : E} {s : RealAt α}
    (hb : Tendsto (fun z : Line α => b z.1) U.line (𝓝 q))
    (hs : RealExpr U s) (hs' : Tendsto s U.line (𝓝 0)) {g : E × ℝ → ℝ}
    (hg : AnalyticAt ℝ g (q,0)) (h0 : ¬ (fun t => g (q,t)) =ᶠ[𝓝 0] 0) :
    Factor U (fun z => g (b z.1,s z)) := by
  obtain ⟨m,c,u,_,_,hu,hn,he⟩ := Hilbert16.exists_weierstrass hg h0
  have hp : RealExpr U (fun z => s z ^ m + ∑ i : Fin m, c (b z.1) i * s z^i.val) :=
    (expr_pow hs m).add (expr_sum _ fun i _ =>
      (RealExpr.parameter U (fun a => c (b a) i)).mul (expr_pow hs i.val))
  have ht := (Bounded.parameter b hb).pair (Bounded.expr hs hs')
  exact ⟨_,_,_,hp,ht.comp hu,hn,ht.tendsto.eventually he⟩

theorem one_variable {b : α → E} {q : E} {s : RealAt α}
    (hb : Tendsto (fun z : Line α => b z.1) U.line (𝓝 q))
    (hs : RealExpr U s) (hs' : Tendsto s U.line (𝓝 0)) {g : E × ℝ → ℝ}
    (hg : AnalyticAt ℝ g (q,0)) : Factor U (fun z => g (b z.1,s z)) := by
  obtain ⟨T⟩ := finiteTaylor hg
  let c := fun a => T.coeff (b a)
  let m := fun a => ‖c a‖
  let v := fun a => (m a)⁻¹ • c a
  have he := ((parameter_limit b hb).prodMk_nhds (real_limit hs hs')).eventually T.identity
  rcases (Factor.parameter U m).either with hz | hn
  · refine (Factor.const U 0).congr ?_
    filter_upwards [he,hz] with z h hk
    have h0 : T.coeff (b z.1) = 0 := norm_eq_zero.mp hk
    simp [h0] at h
    exact h.symm
  have hv : Metric.sphere (0 : Fin T.n → ℝ) 1 ∈ U.line.map (fun z => v z.1) := by
    change ∀ᶠ z : Line α in U.line, v z.1 ∈ Metric.sphere 0 1
    filter_upwards [hn.filter_mono U.line_le] with z hz
    rw [mem_sphere_zero_iff_norm]
    change ‖(‖c z.1‖)⁻¹ • c z.1‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz]
  obtain ⟨l,hl,ht⟩ := (isCompact_sphere 0 1).ultrafilter_le_nhds' _ hv
  have hl' : l ≠ 0 := by rintro rfl; simp at hl
  have ht' : Tendsto (fun z : Line α => (b z.1,v z.1)) U.line (𝓝 (q,l)) :=
    hb.prodMk_nhds ht
  have hF := one_variable_nonzero (b := fun a => (b a,v a)) ht' hs hs'
    (T.kernel_analytic l) (T.kernel_order l hl')
  refine ((Factor.parameter U m).mul hF).congr ?_
  filter_upwards [hn,he] with z hz hh
  change m z.1 * T.kernel ((b z.1,v z.1),s z) = g (b z.1,s z)
  rw [← T.kernel_smul,show m z.1 • v z.1 = T.coeff (b z.1) by
    simp [v,smul_smul,hz,c]]
  exact hh.symm

end Speissegger.Prepare
