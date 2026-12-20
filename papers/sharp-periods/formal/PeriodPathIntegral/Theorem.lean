module

public import PeriodPathIntegral.Smooth

@[expose] public section

/-!
# Logarithmic periods on continuous semialgebraic paths
-/

noncomputable section

namespace SharpPeriods.PathIntegral

open Set Function MeasureTheory Filter PathCocycles
open scoped Topology
set_option autoImplicit false


open SharpLN.LN Cycles Volumes

structure Claims : Prop where
  countable : ∀ (p : Arc ℂ), (∀ t,p t≠0) → ∀ f d : ℝ → ℂ,
    (∀ t : unitInterval,f t=p t) → ∀ {s : Set ℝ},s.Countable →
    (∀ x∈Ioo 0 1 \ s,HasDerivAt f (d x) x) → IntervalIntegrable d volume 0 1 →
    IntervalIntegrable (fun x => d x/f x) volume 0 1 ∧ (∫ x in (0:ℝ)..1,d x/f x)=increment p
  curve : ∀ {m d : ℕ} {g : RealSpace 1 → RealSpace m},Signs (mapGraph (simplex 1) g) d →
    ContinuousOn g (simplex 1) → IntegrableOn (velocity g) (simplex 1) ∧
    ∃ s : Set ℝ, s.Finite ∧ ∀ t∈Ioo 0 1 \ s,DifferentiableAt ℝ g (axis t)
  differential : ∀ {m d : ℕ} {g : RealSpace 1 → RealSpace m},Signs (mapGraph (simplex 1) g) d →
    ContinuousOn g (simplex 1) → ∀ (F : RealSpace m → ℂ) (A : RealSpace m → RealSpace m →L[ℝ] ℂ),
    ContinuousOn A (g '' simplex 1) → (∀ x∈g '' simplex 1,HasFDerivAt F (A x) x) →
    ∀ (p : Arc ℂ),(∀ t,p t≠0) → (∀ t : unitInterval,F (g (axis t.val))=p t) →
    IntegrableOn (fun x => A (g x) (velocity g x)/F (g x)) (simplex 1) ∧
      (∫ y in simplex 1,A (g y) (velocity g y)/F (g y))=increment p

theorem verified : Claims :=
  ⟨formula,fun h q => ⟨velocity_integrable h q,regular h⟩,fun h q => smooth h q⟩


end SharpPeriods.PathIntegral
