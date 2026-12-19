module

public import PeriodCech.Pull
public import PeriodCech.Diagram

@[expose] public section

/-!
# Identification of ordinary and Čech transport
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open Transport

namespace Family.Realization

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {m : ℕ}
  {B : Bundle S X} {U : Set S} {F : Family B U m} {D : Diagram.Bundle (shape m) S}
  (P : F.Realization D) (k : ℕ) {s t : S}

def equiv (hs : s ∈ U) : (D.fiber s).H k ≃ (singular k).obj (B.fiber s) := (P.fiber hs).equiv k

variable (γ : Path s t) (hγ : ∀ i, γ i ∈ U) (hs : s ∈ U) (ht : t ∈ U)

include hγ in
/-- Endpoint comparison on the path pullback identifies the two
transport relations in both directions. This also applies when
the ambient pair is singular and transport is not unique. -/
theorem travels (c : (D.fiber s).H k) (d : (D.fiber t).H k) :
    D.Travels γ k c d ↔ B.Travels γ (singular k) (P.equiv k hs c) (P.equiv k ht d) := by
  let h := P.joint γ hγ γ.continuous
  have h₀ := (P.endpoint γ hγ h 0 γ.source hs).natural c
  have h₁ := (P.endpoint γ hγ h 1 γ.target ht).natural d
  constructor
  · rintro ⟨_,he⟩
    exact h₀.trans ((congrArg ((P.pull γ hγ h).equiv k) he).trans h₁.symm)
  intro he
  refine ⟨h,((P.pull γ hγ h).equiv k).injective ?_⟩
  exact h₀.symm.trans (he.trans h₁)

include hγ in
theorem travels_symm (c : (singular k).obj (B.fiber s)) (d : (singular k).obj (B.fiber t)) :
    D.Travels γ k ((P.equiv k hs).symm c) ((P.equiv k ht).symm d) ↔ B.Travels γ (singular k) c d := by
  rw [P.travels k γ hγ hs ht,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end Family.Realization

namespace Family.Placement

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {m : ℕ}
  {B : Bundle S X} {U : Set S} {F : Family B U m} {D : Diagram.Bundle (shape m) S}
  (P : F.Placement D) (k : ℕ) {s t : S}

def equiv (hs : s ∈ U) : (D.fiber s).H k ≃ (singular k).obj (B.fiber s) := (P.fiber hs).equiv k

variable (γ : Path s t) (hγ : ∀ i, γ i ∈ U) (hs : s ∈ U) (ht : t ∈ U)

include hγ in
theorem travels (c : (D.fiber s).H k) (d : (D.fiber t).H k) :
    D.Travels γ k c d ↔ B.Travels γ (singular k) (P.equiv k hs c) (P.equiv k ht d) :=
  P.realization.travels k γ hγ hs ht c d

include hγ in
theorem travels_symm (c : (singular k).obj (B.fiber s)) (d : (singular k).obj (B.fiber t)) :
    D.Travels γ k ((P.equiv k hs).symm c) ((P.equiv k ht).symm d) ↔ B.Travels γ (singular k) c d := by
  rw [P.travels k γ hγ hs ht,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end Family.Placement
end SharpPeriods.Cech
