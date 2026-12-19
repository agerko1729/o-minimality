module

public import PeriodCech.ComplexInput
public import PeriodCech.Evaluate
public import PeriodCech.Permutation
public import PeriodCech.Periods
public import PeriodCech.Local
public import PeriodSphere.Generators

@[expose] public section

/-!
# Comparison and period theorems for finite Čech complexes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN SharpLN.Filtration Transport Boxes Volumes

def ComparisonClaims : Prop :=
  (∀ (X : Type) [TopologicalSpace X] (A : Set X) m (U : Cover X m)
      (D : Diagram.System (shape m)) (P : U.Atlas A D) k,
    D.Cancel ∧ Function.Surjective (P.compareCycle k) ∧
      (P.compareCycle k).ker = (D.boundaries k).comap (D.cycles k).subtype ∧
      Function.Bijective (P.compare k)) ∧
  (∀ (S X : Type) [TopologicalSpace S] [TopologicalSpace X] m (B : Bundle S X) (U : Set S)
      (F : Family B U m) (D : Diagram.Bundle (shape m) S) (P : F.Realization D) k
      s t (γ : Path s t) (_ : ∀ i, γ i ∈ U) (hs : s ∈ U) (ht : t ∈ U) (c : (D.fiber s).H k) (d : (D.fiber t).H k),
    D.Travels γ k c d ↔ B.Travels γ (singular k) (P.equiv k hs c) (P.equiv k ht d))

theorem comparison_verified : ComparisonClaims :=
  ⟨fun _ _ _ _ _ _ P k => ⟨P.cancel,P.surjective k,P.ker k,P.bijective k⟩,
   fun _ _ _ _ _ _ _ _ _ P k _ _ γ h hs ht => P.travels k γ h hs ht⟩

def PeriodClaims : Prop :=
  (∀ a (X : Type) [TopologicalSpace X] N j (P : Presentation a X N j)
      t (ht : t ∈ P.used),
    ∃! v : (singular P.dimension).obj (P.bundle.fiber t) →ₗ[ℂ] ℂ, P.Evaluates ht v) ∧
  (∀ (K K' : ℕ → ℕ) j, Converse.Included (Periods (Given j) K) (Sphere.Generated K')) ∧
  (∀ j, j+581 ≤ 2^20 → IntegralBound (Counts.upper 252) → Conclusion (Given j) periodFormat)

theorem periods_verified : PeriodClaims :=
  ⟨fun _ _ _ _ _ P _ ht => P.unique_ordinary ht,
   fun K K' j => included (Sphere.all_integrals K') j K,
   fun _ h hi => periods hi h⟩

def Claims := ComparisonClaims ∧ PeriodClaims

theorem verified : Claims := ⟨comparison_verified,periods_verified⟩
end SharpPeriods.Cech
