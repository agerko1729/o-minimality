module

public import Speissegger.Subanalytic.Algebra

@[expose] public section

/-! # Finite-dimensional tuples over a local algebra -/

noncomputable section
open Set Filter
open scoped Topology
namespace Speissegger.Subanalytic.Algebra

variable {X E F : Type} {p : Place X} (K : Algebra p)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def Maps (f : X → E) : Prop := ∀ L : E →L[ℝ] ℝ, K.mem (L ∘ f)

theorem maps_const (a : E) : K.Maps (fun _ => a) := fun L => K.const (L a)

theorem maps_real {f : X → ℝ} (hf : K.mem f) : K.Maps f := by
  intro L
  refine K.congr (K.mul hf (K.const (L 1))) (.of_forall fun x => ?_)
  change f x * L 1 = L (f x)
  simpa only [smul_eq_mul,mul_one] using (L.map_smul (f x) 1).symm

theorem of_maps {f : X → ℝ} (hf : K.Maps f) : K.mem f := hf (ContinuousLinearMap.id ℝ ℝ)

theorem maps_pair {f : X → E} {g : X → F} (hf : K.Maps f) (hg : K.Maps g) :
    K.Maps (fun x => (f x,g x)) := by
  intro L
  have h := K.add (hf (L.comp (ContinuousLinearMap.inl ℝ E F)))
    (hg (L.comp (ContinuousLinearMap.inr ℝ E F)))
  refine K.congr h (.of_forall fun x => ?_)
  change L (f x,0) + L (0,g x) = L (f x,g x)
  simp [← map_add]

theorem maps_pi {ι : Type} [Fintype ι] {f : X → ι → ℝ} (hf : ∀ i, K.mem (fun x => f x i)) :
    K.Maps f := by
  classical
  intro L
  have h : K.mem (fun x => ∑ i, f x i * L (Pi.single i 1)) :=
    K.sum _ (fun i _ => K.mul (hf i) (K.const _))
  refine K.congr h (.of_forall fun x => ?_)
  have hh : (∑ i, f x i • Pi.single i (1:ℝ)) = f x := by
    simp [← Pi.single_smul,Finset.univ_sum_single]
  change _ = L (f x)
  conv_rhs => rw [← hh]
  simp only [map_sum,map_smul,smul_eq_mul]

theorem component {ι : Type} [Fintype ι] {f : X → ι → ℝ} (h : K.Maps f) (i : ι) :
    K.mem (fun x => f x i) := h (ContinuousLinearMap.proj i)

variable [FiniteDimensional ℝ E] {f : X → E} {b : E}

theorem lift_maps (hf : K.Maps f) (ht : Tendsto f p.u (𝓝 b)) : Tendsto f p.l (𝓝 b) := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have h := e.continuous.continuousAt.tendsto.comp ht
  have hm : Tendsto (e ∘ f) p.l (𝓝 (e b)) := tendsto_pi_nhds.mpr fun i =>
    K.lift (hf ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)) (tendsto_pi_nhds.mp h i)
  simpa [Function.comp_def] using e.symm.continuous.continuousAt.tendsto.comp hm

theorem analytic (hf : K.Maps f) (ht : Tendsto f p.l (𝓝 b)) {g : E → ℝ}
    (hg : AnalyticAt ℝ g b) : K.mem (g ∘ f) := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have hi : ∀ i, K.mem (fun x => e (f x) i) :=
    fun i => hf ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)
  have h := K.comp (f := e ∘ f) hi (e.continuous.continuousAt.tendsto.comp ht)
    (hg.comp_of_eq (e.symm.analyticAt (e b)) (e.symm_apply_apply b))
  simpa [Function.comp_def] using h

theorem maps_analytic (hf : K.Maps f) (ht : Tendsto f p.l (𝓝 b)) {g : E → F}
    (hg : AnalyticAt ℝ g b) : K.Maps (g ∘ f) := by
  intro L
  exact K.analytic hf ht ((L.analyticAt _).comp hg)

end Speissegger.Subanalytic.Algebra
