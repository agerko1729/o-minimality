module

public import PeriodCech.Placement

@[expose] public section

/-!
# Construction of the relative Čech diagram from open subsets
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open Transport

namespace Family

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {m : ℕ}
  {B : Bundle S X} {U : Set S} (F : Family B U m)

/-- Use as ambient space for node i the union of its fibers.
Only these subspaces, never the common ambient space X, need
semialgebraic coordinates. -/
def ambient (i : Index m) := {x | ∃ s ∈ U, x ∈ F.locus i s}

def used (i : Index m) (s : S) := {x : F.ambient i | s ∈ U ∧ x.val ∈ F.locus i s}

def forget {i j : Index m} (e : (shape m).Edge i j) (s : S) : C(F.used j s,F.used i s) where
  toFun x := by
    have h := F.locus_mono (adj e) s x.2.2
    exact ⟨⟨x.val.val,s,x.2.1,h⟩,x.2.1,h⟩
  continuous_toFun := by
    exact ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

def diagram : Diagram.Bundle (shape m) S where
  X i := TopCat.of (F.ambient i)
  locus := F.used
  map _ _ := F.forget

def placement : F.Placement F.diagram where
  map i := incl (F.ambient i)
  embedding _ := Topology.IsEmbedding.subtypeVal
  image s hs i := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy.2
    exact fun h => ⟨⟨x,s,hs,h⟩,⟨hs,h⟩,rfl⟩
  comm _ _ _ _ _ _ := rfl

end Family
end SharpPeriods.Cech
