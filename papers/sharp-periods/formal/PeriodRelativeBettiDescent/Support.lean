module

public import PeriodRelativeBetti.Cover

@[expose] public section

/-!
# Integral singular chains supported in a subspace
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Descent

open scoped BigOperators

open Set Cycles IntegralChains
open scoped Classical

variable {X : Type} [TopologicalSpace X] {U W V : Set X} {n : ℕ}

abbrev L (U : Set X) (n : ℕ) := (enter U n).range

theorem supported (U : Set X) (n : ℕ) : L U n = IntegralChains.supports (Chains.within U n) :=
  mapping_range U n

theorem mono (h : U ⊆ W) : L U n ≤ L W n := by
  rw [supported,supported]
  exact fun _ hc _ hs x => h (hc hs x)

theorem in_all (c : Chain X n) : c ∈ L univ n := by
  rw [supported]
  exact fun _ _ _ => mem_univ _

theorem in_down {c : Chain X n} (h : c ∈ L U n) : down X n c ∈ L U n.pred := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨down U n a,(mapping_down _ _ _).symm⟩

theorem in_bdry {c : Chain X (n+1)} (h : c ∈ L U (n+1)) : boundary X n c ∈ L U n := in_down h

theorem in_meet {c : Chain X n} (hu : c ∈ L U n) (hw : c ∈ L W n) : c ∈ L (U ∩ W) n :=
  intersection _ _ _ hu hw

theorem meet_sup {c : Chain X n} (hc : c ∈ L U n) (hs : c ∈ L W n ⊔ L V n) :
    c ∈ L (U ∩ W) n ⊔ L (U ∩ V) n := by
  simp only [supported,supports,← Finsupp.supported_union] at hc hs ⊢
  intro σ hσ
  exact (hs hσ).imp (fun e x => ⟨hc hσ x,e x⟩) (fun e x => ⟨hc hσ x,e x⟩)

/-- Integral chains in U relative to the part in V are acyclic. -/
def Acyclic (U V : Set X) := ∀ n (c : Chain X n), c ∈ L U n → down X n c ∈ L V n.pred →
  ∃ d ∈ L U (n+1), c - boundary X n d ∈ L V n

theorem Acyclic.of_subset (h : U ⊆ V) : Acyclic U V := fun n c hc _ =>
  ⟨0,(L U _).zero_mem,by simpa using mono h hc⟩

end SharpPeriods.RelativeBetti.Descent
