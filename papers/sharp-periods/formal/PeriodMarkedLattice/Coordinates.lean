module

public import PeriodBoundaryPull
public import PeriodMarkedWeights

@[expose] public section

/-!
# Coordinate subspaces of a Hodge frame
-/

noncomputable section

namespace SharpPeriods.MarkedLattice

open Set Function Filter BoundaryLattice BoundaryPull CurveTest CurveTest.DiscGerm
open SharpPeriods.Lattice (Row)
open scoped Topology Classical CurveTest CurveTest.DiscGerm
set_option autoImplicit false

variable {r l m n : ℕ}


section coordinate
variable (R : Type) [CommRing R] (a b : Set (Fin r))

def band : Submodule R (Row R r) where
  carrier := {v|∀ i,i∉a → v i=0}
  zero_mem' _ _ := rfl
  add_mem' hx hy i e := by simp [hx i e,hy i e]
  smul_mem' _ _ h i e := by simp [h i e]

theorem mono : Monotone (band (r:=r) R) :=
  fun _ _ h _ q i n => q i (fun m => n (h m))

@[simp] theorem all : band R (univ : Set (Fin r))=⊤ :=
  top_unique (fun _ _ i h => (h (mem_univ i)).elim)
@[simp] theorem empty : band R (∅ : Set (Fin r))=⊥ :=
  bot_unique (fun _ h => funext (fun i => h i (by simp)))

theorem support : band R a=Submodule.span R (Pi.basisFun R (Fin r) '' a) := by
  apply le_antisymm
  · intro v h
    rw [← (Pi.basisFun R (Fin r)).sum_repr v]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i∈a
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
    simp [h i hi]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩ i hi
  have ne : i≠j := by rintro rfl;exact hi hj
  simp [Pi.basisFun_apply,ne]

def restrict : Module.End R (Row R r) where
  toFun v i := if i∈a then v i else 0
  map_add' _ _ := by ext i;by_cases h : i∈a <;> simp [h]
  map_smul' _ _ := by ext i;by_cases h : i∈a <;> simp [h]

theorem projects (d : ℤ → Set (Fin r)) :
    BoundaryFlag.Projects (band R ∘ d) (band R a) (restrict R a) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨v,rfl⟩ i hi
    exact ite_eq_right hi
  · intro v h
    funext i
    by_cases hi : i∈a
    · exact ite_eq_left hi
    exact (ite_eq_right hi).trans (h i hi).symm
  intro p v hv i hi
  change (if i∈a then v i else 0)=0
  rw [hv i hi,ite_self]
end coordinate


end SharpPeriods.MarkedLattice
