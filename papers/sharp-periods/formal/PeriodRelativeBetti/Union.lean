module

public import PeriodRelativeBetti.MayerVietoris
public import PeriodRelativeBetti.Homotopy

@[expose] public section

/-!
# Finite type from finite covers with finite-type intersections
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open Set CategoryTheory
open scoped Classical

namespace IntegralChains

variable {X : Type} [TopologicalSpace X]

abbrev HasFinite (U : Set X) := FiniteType U

def unnest {A B : Set X} (h : A ⊆ B) : ↥((Subtype.val : B → X) ⁻¹' A) ≃ₜ A where
  toFun x := ⟨x.val.val,x.2⟩
  invFun x := ⟨⟨x.val,h x.2⟩,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem union {A B : Set X} (ha : IsOpen A) (hb : IsOpen B) (hA : FiniteType A) (hB : FiniteType B)
    (hAB : HasFinite (A ∩ B)) : HasFinite (A ∪ B) := by
  let f : ↥(A ∪ B) → X := Subtype.val
  exact cover (f ⁻¹' A) (f ⁻¹' B) (ha.preimage continuous_subtype_val) (hb.preimage continuous_subtype_val)
    (fun x => x.2) (hA.homeo (unnest subset_union_left).symm) (hB.homeo (unnest subset_union_right).symm)
    (FiniteType.homeo hAB (unnest (inter_subset_left.trans subset_union_left)).symm)

variable {ι : Type} (Q : ι → Set X) (s : Finset ι)

private theorem union_aux (ho : ∀ i ∈ s, IsOpen (Q i)) (W : Set X) (hw : IsOpen W)
    (h : ∀ t : Finset ι, t ⊆ s → t.Nonempty → HasFinite (W ∩ ⋂ i ∈ t, Q i)) :
    HasFinite (W ∩ ⋃ i ∈ s, Q i) := by
  induction s using Finset.induction generalizing W with
  | empty => simpa using empty X
  | insert a s ha ih =>
    have oa := ho a (by simp)
    have os := fun i (hi : i ∈ s) => ho i (Finset.mem_insert_of_mem hi)
    have hm : HasFinite (W ∩ Q a) := by simpa using h {a} (by simp) (by simp)
    have hs := ih os W hw (fun t ht => h t (ht.trans (Finset.subset_insert _ _)))
    have hz := ih os (W ∩ Q a) (hw.inter oa) (fun t ht _ => by
      have hb := h (insert a t) (Finset.insert_subset_insert _ ht) (by simp)
      simpa [inter_assoc] using hb)
    have he : (W ∩ Q a) ∩ (W ∩ ⋃ i ∈ s, Q i) = (W ∩ Q a) ∩ ⋃ i ∈ s, Q i := by ext; simp only [mem_inter_iff]; tauto
    rw [← he] at hz
    have hb := union (hw.inter oa) (hw.inter (isOpen_biUnion os)) hm hs hz
    simpa [inter_union_distrib_left] using hb

theorem finite_cover (ho : ∀ i ∈ s, IsOpen (Q i)) (hc : ∀ x : X, ∃ i ∈ s, x ∈ Q i)
    (h : ∀ t : Finset ι, t ⊆ s → t.Nonempty → HasFinite (⋂ i ∈ t, Q i)) : FiniteType X := by
  have he : (⋃ i ∈ s, Q i) = univ := eq_univ_of_forall fun x => by
    obtain ⟨i,hi,hx⟩ := hc x
    exact mem_iUnion₂.mpr ⟨i,hi,hx⟩
  have h' := union_aux Q s ho univ isOpen_univ (fun t ht hn => by simpa using h t ht hn)
  rw [he,univ_inter] at h'
  exact FiniteType.homeo h' (Homeomorph.Set.univ _)

end IntegralChains

end SharpPeriods.RelativeBetti
