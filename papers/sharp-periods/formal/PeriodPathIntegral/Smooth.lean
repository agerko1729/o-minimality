module

public import PeriodPathIntegral.Affine

@[expose] public section

/-!
# Pullback of the logarithmic differential of a continuously differentiable unit
-/

noncomputable section

namespace SharpPeriods.PathIntegral

open Set Function MeasureTheory Filter PathCocycles
open scoped Topology
set_option autoImplicit false

open SharpLN.LN Cycles Volumes
variable {m d : ℕ} (g : RealSpace 1 → RealSpace m)
variable {g} (h : Signs (mapGraph (simplex 1) g) d) (q : ContinuousOn g (simplex 1))
  (F : RealSpace m → ℂ) (A : RealSpace m → RealSpace m →L[ℝ] ℂ)
  (a : ContinuousOn A (g '' simplex 1)) (b : ∀ x∈g '' simplex 1,HasFDerivAt F (A x) x)
include h q a

theorem coefficient : IntegrableOn (fun x => A (g x) (velocity g x)) (simplex 1) := by
  have r : ContinuousOn (fun x => A (g x)) (simplex 1) := a.comp q (mapsTo_image g _)
  have c (i : Fin m) : IntegrableOn (fun x => velocity g x i) (simplex 1) := by
    simpa only [coordinate] using minor_integrable (fun _ => i) h (compact_simplex 1) q
  have e (x : RealSpace 1) : A (g x) (velocity g x)=∑ i,velocity g x i • A (g x) (frame m i) := by
    simpa only [Pi.basisFun_repr,frame,map_sum,map_smul] using
      congrArg (A (g x)) ((Pi.basisFun ℝ (Fin m)).sum_repr (velocity g x)).symm
  simp_rw [e]
  exact integrable_finsetSum _ (fun i _ => (c i).smul_continuousOn (r.clm_apply continuousOn_const)
    (compact_simplex 1))

include b

theorem smooth (p : Arc ℂ) (hp : ∀ t,p t≠0) (e : ∀ t : unitInterval,F (g (axis t.val))=p t) :
    IntegrableOn (fun x => A (g x) (velocity g x)/F (g x)) (simplex 1) ∧
      (∫ y in simplex 1,A (g y) (velocity g y)/F (g y))=increment p := by
  obtain ⟨s,hs,hg⟩ := regular h
  let f := fun t => F (g (axis t))
  let d := fun t => A (g (axis t)) (velocity g (axis t))
  have u : ∀ x∈Ioo 0 1 \ s,HasDerivAt f (d x) x := by
    intro x hx
    exact (b _ ⟨_,mem_of_mem_nhds (neighborhood hx.1),rfl⟩).comp_hasDerivAt x (derivative g (hg x hx))
  have t := formula p hp f d e hs.countable u (integrable (coefficient h q A a))
  let L := fun x => A (g x) (velocity g x)/F (g x)
  refine ⟨?_,(integral L).symm.trans t.2⟩
  apply (preserving.integrableOn_comp_preimage equiv.measurableEmbedding).mp
  change IntegrableOn (fun x => d x/f x) (axis ⁻¹' simplex 1)
  rw [interval]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp t.1


end SharpPeriods.PathIntegral
