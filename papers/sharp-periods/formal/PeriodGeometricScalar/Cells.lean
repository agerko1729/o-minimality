module

public import PeriodGeometricPeriods.Language
public import PeriodDomains.Decomposition

@[expose] public section

/-!
# Finite semialgebraic covers by contractible cells
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricScalar

open GeometricPeriods AlgebraicBundle Volumes Stokes.Description
open SharpLN.LN SharpLN.Filtration Converse
open scoped Schemes

open Boxes SharpLN.Delineation
variable {n : ℕ}

theorem cells {Y : Set (RealSpace n)} (h : Described (· ∈ Y)) :
    ∃ I : Finset (Set (RealSpace n)), Y = ⋃ E ∈ I, E ∧
      ∀ E ∈ I, IsCell E ∧ Described (· ∈ E) := by
  obtain ⟨_,s,hs,hb⟩ := h
  obtain ⟨T,ht,_⟩ := common_elimination s hb
  let a := T.tests n
  have hi : (region a '' Y).Finite := (regions_finite a).subset (image_subset_range ..)
  refine ⟨hi.toFinset,?_,?_⟩
  · ext x
    simp only [mem_iUnion,Finite.mem_toFinset]
    constructor
    · exact fun hx => ⟨_,⟨x,hx,rfl⟩,reg_refl a x⟩
    · rintro ⟨_,⟨y,hy,rfl⟩,hx⟩
      exact (hs y x (fun p hp => (hx p (ht hp)).1)).mp hy
  intro E he
  obtain ⟨x,_,rfl⟩ := hi.mem_toFinset.mp he
  have e : Invariant a (region a x) := fun _ _ hh =>
    ⟨fun hz => reg_trans hz hh,fun hz => reg_trans hz (reg_symm hh)⟩
  exact ⟨region_isCell (T.cylindrical n le_rfl) _,_,_,doubled_decides e,listBound_of_budget _⟩

theorem finite_union {L : Assignment} {α : Type} {I : Finset α} {f : α → Set (RealSpace n)}
    (h : ∀ i ∈ I, Def L (f i)) : Def L (⋃ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self ..)).union (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem graph_union {L : Assignment} {α : Type} {I : Finset α} {Y : α → Set (RealSpace n)}
    {m : ℕ} {f : RealSpace n → RealSpace m} (h : ∀ i ∈ I, Def L (Cycles.mapGraph (Y i) f)) :
    Def L (Cycles.mapGraph (⋃ i ∈ I, Y i) f) := by
  have e : Cycles.mapGraph (⋃ i ∈ I, Y i) f = ⋃ i ∈ I, Cycles.mapGraph (Y i) f := by
    ext
    simp only [Cycles.mapGraph,mem_ofPred_eq,mem_iUnion,exists_and_right]
  rw [e]
  exact finite_union h

end SharpPeriods.GeometricScalar
