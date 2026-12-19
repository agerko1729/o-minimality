module

public import PeriodCech.Classes

@[expose] public section

/-!
# Naturality for morphisms of topological pairs and Čech diagrams
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open Transport CategoryTheory

namespace Cover.Atlas

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m k : ℕ}
  {U : Cover X m} {V : Cover Y m} {A : Set X} {B : Set Y}
  {D E : Diagram.System (shape m)} (T : U.Atlas A D) (S : V.Atlas B E)
  (f : D.Morphism E) (g : pair A ⟶ pair B)

def Commutes := ∀ i, (underlying g).comp (T.map i) = (S.map i).comp (f.map i)

variable {T S f g}

theorem Commutes.project (h : T.Commutes S f g) (x : D.Total) :
    mapping (underlying g) k (T.project k x) = S.project k (f.lift x) := by
  change mapping _ _ (∑ i, T.column (single i) k (x k (single i))) =
    ∑ i, S.column (single i) k (mapping (f.map (single i)) k (x k (single i)))
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [column,← mapping_comp,h (single i)]

/-- The comparison commutes with any morphism of pairs
that maps each cover chart into its namesake. -/
theorem Commutes.natural (h : T.Commutes S f g) (x : D.H k) :
    (singular k).map g (T.equiv k x) = S.equiv k (f.classes k x) := by
  obtain ⟨v,rfl⟩ := D.project_surjective k x
  rw [equiv_project,f.on_class,equiv_project]
  have he := (T.represents k v).map g
  rw [h.project v.val] at he
  exact image_injective B k (he.symm.trans (S.represents k (f.cycles k v)))

end Cover.Atlas
end SharpPeriods.Cech
