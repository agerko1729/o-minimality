module

public import Speissegger.FamilyQuestion
public import Speissegger.Subanalytic.Formulas

@[expose] public section
noncomputable section
open Set FirstOrder.Language FirstOrder.Language.Structure DulacOmin
namespace Speissegger.FamilyQuestion

set_option autoImplicit false

def inputOperation : {k : ℕ} → Operation k → Subanalytic.ran.Functions k
  | _, .constant a => Named.Operations.constant a
  | _, .add => Named.Operations.add
  | _, .multiply => Named.Operations.mul
  | _, .negate => Named.Operations.neg
  | _, .restricted a b f h => Named.Operations.restricted a b f h

def inputRelation : {k : ℕ} → Relation k → Subanalytic.ran.Relations k
  | _, .less => Named.Relations.lt

def embed : restrictedField →ᴸ Subanalytic.ran where
  onFunction := @inputOperation
  onRelation := @inputRelation

instance : embed.IsExpansionOn ℝ where
  map_onFunction f _ := by cases f <;> rfl
  map_onRelation r _ := by cases r; rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

theorem Given.global (h : Given restrictedField S) : Subanalytic.Global S := by
  obtain ⟨n,T,e,h,he⟩ := h
  exact ⟨n,T,e,h.map_expansion embed,he⟩

abbrev expanded (U : Set (ℝ → ℝ)) := Question.language U (Named.allRelations sourceAtoms)

variable [FiniteDimensional ℝ E] {U : Set (ℝ → ℝ)}

theorem Given.definable (h : Given (expanded U) S) (hL : Interprets sourceAtoms (expanded U)) :
    Definable sourceAtoms S := by
  obtain ⟨n,T,e,h,rfl⟩ := h
  exact (hL.definable h).pull e

theorem names (h : Definable sourceAtoms S) : Names (expanded U) S :=
  fun _ e => ⟨Question.Predicate.named _ (h.pull e),fun _ => Iff.rfl⟩

end Speissegger.FamilyQuestion
