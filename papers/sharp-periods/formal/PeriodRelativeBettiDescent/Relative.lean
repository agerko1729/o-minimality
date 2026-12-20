module

public import PeriodRelativeBettiDescent.Lifting

@[expose] public section

/-!
# Integral acyclicity and the inclusion of an intersection
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Descent

open scoped BigOperators

open Set CategoryTheory Cycles IntegralChains
open scoped Classical

variable {X : Type} [TopologicalSpace X] (U V : Set X)

def into : C(↥(U ∩ V),↥U) := includeMap inter_subset_left

theorem into_inj : Function.Injective (into U V) := fun _ _ h => Subtype.ext (congrArg (fun x : U => x.val) h)

theorem in_iff (n : ℕ) (c : Chain U n) :
    c ∈ (mapping (into U V) n).range ↔ enter U n c ∈ L V n := by
  constructor
  · rintro ⟨e,rfl⟩
    rw [into,nest]
    exact mono inter_subset_right ⟨e,rfl⟩
  intro h
  obtain ⟨b,hb⟩ := in_meet (show enter U n c ∈ L U n from ⟨c,rfl⟩) h
  exact ⟨b,enter_inj U n ((nest _ _ _ _ b).trans hb)⟩

theorem acyclic_iff : Acyclic U V ↔ Preserves (into U V) := by
  constructor
  · intro h
    refine Lifts.preserves _ (into_inj U V) fun n c hc => ?_
    obtain ⟨_,⟨d,rfl⟩,hd⟩ := h n (enter U n c) ⟨c,rfl⟩ (by rw [mapping_down];exact (in_iff _ _ _ _).mp hc)
    refine ⟨d,(in_iff U V _ _).mpr ?_⟩
    rwa [map_sub,← bdry_map]
  rintro h n _ ⟨c,rfl⟩ hc
  obtain ⟨d,hd⟩ := h.lifts _ (into_inj U V) n c ((in_iff U V _ _).mpr (by rwa [mapping_down] at hc))
  refine ⟨enter U _ d,⟨d,rfl⟩,?_⟩
  rw [bdry_map,← map_sub]
  exact (in_iff U V _ _).mp hd

theorem absolute (h : Acyclic univ V) : Preserves (Chains.incl V) := by
  refine Lifts.preserves _ Subtype.val_injective fun n c hc => ?_
  obtain ⟨d,_,hd⟩ := h n c (in_all c) hc
  exact ⟨d,hd⟩

end SharpPeriods.RelativeBetti.Descent
