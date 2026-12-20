module

public import PeriodRelativeBetti.Finite

@[expose] public section

/-!
# Eventual vanishing of integral homology and open covers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Degrees

open scoped BigOperators

open Set CategoryTheory IntegralChains
open scoped Classical

def Bounded (X : Type) [TopologicalSpace X] :=
  ∃ n : ℕ, ∀ k ≥ n, Subsingleton (IntegralChains.H X k)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem Bounded.homeo (h : Bounded X) (e : X ≃ₜ Y) : Bounded Y := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,fun k hk => ?_⟩
  let _ := hn k hk
  let f : IntegralChains.H X k ≃ₗ[ℤ] IntegralChains.H Y k :=
    ((IntegralChains.singular k).mapIso (TopCat.isoOfHomeo e)).toLinearEquiv
  exact f.surjective.subsingleton

theorem disconnected (X : Type) [TopologicalSpace X] [TotallyDisconnectedSpace X] : Bounded X :=
  ⟨1,fun n hn => ModuleCat.isZero_iff_subsingleton.mp
    (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ n Z (TopCat.of X) (by omega))⟩

theorem empty (X : Type) [TopologicalSpace X] : Bounded (∅ : Set X) := disconnected _

theorem contractible {x : X} {U : Set X} (hx : x ∈ U) (K : Contraction x U) : Bounded U := by
  let f := TopCat.ofHom (ContinuousMap.const (↥U) ())
  let g := TopCat.ofHom (ContinuousMap.const Unit (⟨x,hx⟩ : U))
  let h : TopCat.Homotopy (f ≫ g) (𝟙 _) := {
    toFun := fun z => ⟨K.path z,K.within z.1 z.2⟩
    continuous_toFun := K.path.continuous.subtype_mk _
    map_zero_left := fun z => Subtype.ext (K.start z)
    map_one_left := fun z => Subtype.ext (K.finish z) }
  obtain ⟨n,hn⟩ := disconnected Unit
  refine ⟨n,fun k hk => ?_⟩
  let _ := hn k hk
  let P := IntegralChains.singular k
  have he : P.map f ≫ P.map g = 𝟙 _ := by
    rw [← Functor.map_comp]
    exact (h.congr_homologyMap_singularChainComplexFunctor Z k).trans (P.map_id _)
  have hg : Function.Surjective (P.map g) := fun x => ⟨P.map f x,ConcreteCategory.congr_hom he x⟩
  let _ : Subsingleton (P.obj (TopCat.of Unit)) := hn k hk
  exact hg.subsingleton

theorem cover (U W : Set X) (hu : IsOpen U) (hw : IsOpen W) (h : ∀ x, x ∈ U ∨ x ∈ W)
    (ha : Bounded U) (hb : Bounded W) (hc : Bounded ↥(U ∩ W)) : Bounded X := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  refine ⟨max (max a b) (c+1),fun n hn => ?_⟩
  let _ := ha n (by omega)
  let _ := hb n (by omega)
  let _ := hc n.pred (by rw [Nat.pred_eq_sub_one];omega)
  have hh : Function.Surjective (join U W n) := by
    intro x
    obtain ⟨v,rfl⟩ := cut_surjective U W n hu hw h x
    exact IntegralChains.joins U W n v (Subsingleton.elim _ _)
  exact hh.subsingleton

abbrev Bound (U : Set X) := Bounded U

theorem union {A B : Set X} (ha : IsOpen A) (hb : IsOpen B) (hA : Bounded A) (hB : Bounded B)
    (hAB : Bound (A ∩ B)) : Bound (A ∪ B) := by
  let f : ↥(A ∪ B) → X := Subtype.val
  exact cover (f ⁻¹' A) (f ⁻¹' B) (ha.preimage continuous_subtype_val) (hb.preimage continuous_subtype_val)
    (fun x => x.2) (hA.homeo (unnest subset_union_left).symm) (hB.homeo (unnest subset_union_right).symm)
    (Bounded.homeo hAB (unnest (inter_subset_left.trans subset_union_left)).symm)

variable {ι : Type} (Q : ι → Set X) (s : Finset ι)

private theorem union_aux (ho : ∀ i ∈ s, IsOpen (Q i)) (W : Set X) (hw : IsOpen W)
    (h : ∀ t : Finset ι, t ⊆ s → t.Nonempty → Bound (W ∩ ⋂ i ∈ t, Q i)) :
    Bound (W ∩ ⋃ i ∈ s, Q i) := by
  induction s using Finset.induction generalizing W with
  | empty => simpa using empty X
  | insert a s ha ih =>
    have oa := ho a (by simp)
    have os := fun i (hi : i ∈ s) => ho i (Finset.mem_insert_of_mem hi)
    have hm : Bound (W ∩ Q a) := by simpa using h {a} (by simp) (by simp)
    have hs := ih os W hw (fun t ht => h t (ht.trans (Finset.subset_insert _ _)))
    have hz := ih os (W ∩ Q a) (hw.inter oa) (fun t ht _ => by
      have hb := h (insert a t) (Finset.insert_subset_insert _ ht) (by simp)
      simpa [inter_assoc] using hb)
    have he : (W ∩ Q a) ∩ (W ∩ ⋃ i ∈ s, Q i) = (W ∩ Q a) ∩ ⋃ i ∈ s, Q i := by ext; simp only [mem_inter_iff]; tauto
    rw [← he] at hz
    have hb := union (hw.inter oa) (hw.inter (isOpen_biUnion os)) hm hs hz
    simpa [inter_union_distrib_left] using hb

theorem finite_cover (ho : ∀ i ∈ s, IsOpen (Q i)) (hc : ∀ x : X, ∃ i ∈ s, x ∈ Q i)
    (h : ∀ t : Finset ι, t ⊆ s → t.Nonempty → Bound (⋂ i ∈ t, Q i)) : Bounded X := by
  have he : (⋃ i ∈ s, Q i) = univ := eq_univ_of_forall fun x => by
    obtain ⟨i,hi,hx⟩ := hc x
    exact mem_iUnion₂.mpr ⟨i,hi,hx⟩
  have h' := union_aux Q s ho univ isOpen_univ (fun t ht hn => by simpa using h t ht hn)
  rw [he,univ_inter] at h'
  exact Bounded.homeo h' (Homeomorph.Set.univ _)

end SharpPeriods.RelativeBetti.Degrees
