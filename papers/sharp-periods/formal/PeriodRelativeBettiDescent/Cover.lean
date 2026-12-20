module

public import PeriodRelativeBettiDescent.Glue

@[expose] public section

/-!
# Homology descent along a finite open cover
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Descent

open scoped BigOperators

open Set Cycles IntegralChains
open scoped Classical

variable {X : Type} [TopologicalSpace X] {U W D V : Set X}

theorem open_inter (h : IsOpen U) (hw : W ⊆ D) : OpenIn W (D ∩ U) := by
  have e : ((Subtype.val : W → X) ⁻¹' (D ∩ U)) = Subtype.val ⁻¹' U :=
    Set.ext fun x => and_iff_right (hw x.2)
  rw [OpenIn,e]
  exact h.preimage continuous_subtype_val

theorem Acyclic.merge (hu : IsOpen U) (hw : IsOpen W)
    (h₁ : Acyclic (D ∩ U) V) (h₂ : Acyclic (D ∩ W) V) (h₃ : Acyclic ((D ∩ U) ∩ W) V) :
    Acyclic (D ∩ (U ∪ W)) V := by
  have he : (D ∩ U) ∩ (D ∩ W) = (D ∩ U) ∩ W := by ext; simp only [mem_inter_iff]; tauto
  have hd : D ∩ U ∪ D ∩ W ⊆ D := union_subset inter_subset_left inter_subset_left
  rw [inter_union_distrib_left]
  exact h₁.union h₂ (he.symm ▸ h₃) (open_inter hu hd) (open_inter hw hd)

variable {ι : Type} (S : ι → Set X) (T : Set X → Prop)

theorem finite_union (ho : ∀ i, IsOpen (S i))
    (hz : ∀ A, T A → ∀ i, T (A ∩ S i)) (ht : ∀ A, T A → ∀ i, Acyclic (A ∩ S i) V)
    (s : Finset ι) : ∀ A, T A → Acyclic (A ∩ ⋃ i ∈ s, S i) V := by
  induction s using Finset.induction_on with
  | empty => intro A _;simp;exact Acyclic.of_subset (empty_subset _)
  | insert i s _ ih =>
    intro A h
    rw [Finset.set_biUnion_insert]
    exact Acyclic.merge (ho i) (isOpen_iUnion fun j => isOpen_iUnion fun _ => ho j)
      (ht A h i) (ih A h) (ih _ (hz A h i))

theorem finite_cover [Fintype ι] (ho : ∀ i, IsOpen (S i)) (hc : ∀ x, ∃ i, x ∈ S i)
    (hz : ∀ A, T A → ∀ i, T (A ∩ S i)) (ht : ∀ A, T A → ∀ i, Acyclic (A ∩ S i) V)
    (hD : T D) : Acyclic D V := by
  have he : (⋃ i ∈ Finset.univ, S i) = univ := eq_univ_of_forall fun x => by
    obtain ⟨i,hi⟩ := hc x
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hi⟩
  simpa only [he,inter_univ] using finite_union S T ho hz ht Finset.univ D hD

end SharpPeriods.RelativeBetti.Descent
