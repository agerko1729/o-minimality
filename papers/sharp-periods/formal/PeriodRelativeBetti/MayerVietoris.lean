module

public import PeriodRelativeBetti.Cover

@[expose] public section

/-!
# Finite generation of integral singular homology across an open union
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open Set CategoryTheory Cycles
open scoped Classical

namespace IntegralChains

variable {X : Type} [TopologicalSpace X] (U W : Set X) (n : ℕ)

local instance : Module ℤ (H U n × H W n) := Prod.instModule

def join : H U n × H W n →ₗ[ℤ] H X n :=
  ((singular n).map (TopCat.ofHom (Chains.incl U))).hom.coprod
    ((singular n).map (TopCat.ofHom (Chains.incl W))).hom

theorem fill (v : cuts U W n) (h : seamClass U W n v = 0) :
    ∃ e : Chain ↥(U ∩ W) n, down X n (enter (U ∩ W) n e) = down X n (enter U n v.val.2.1) := by
  cases n with
  | zero => exact ⟨0,rfl⟩
  | succ n =>
    obtain ⟨e,he⟩ := (cls_zero n v.val.1.2).mp h
    refine ⟨e,?_⟩
    rw [mapping_down,show down _ _ e = _ from he]
    exact v.property.2.symm

theorem joins (v : cuts U W n) (h : seamClass U W n v = 0) : fullClass U W n v ∈ (join U W n).range := by
  obtain ⟨e,he⟩ := fill U W n v h
  let a := v.val.2.1 - mapping (includeMap inter_subset_left) n e
  let b := v.val.2.2 + mapping (includeMap inter_subset_right) n e
  have ha : a ∈ closed U n := by
    apply (enter_closed U n a).mp
    change down X n (enter U n a) = 0
    rw [show a = _ - _ from rfl,map_sub,nest,map_sub,he,sub_self]
  have ee : enter U n a + enter W n b = v.val.1.1.val := by
    unfold a b
    rw [map_sub,map_add,nest,nest,v.property.1]
    abel
  have hb : b ∈ closed W n := by
    apply (enter_closed W n b).mp
    have hh := (closed X n).sub_mem v.val.1.1.2 ((enter_closed U n a).mpr ha)
    simpa only [← ee,add_sub_cancel_left] using hh
  let z : closed U n := ⟨a,ha⟩
  let w : closed W n := ⟨b,hb⟩
  refine ⟨(cls U n z,cls W n w),?_⟩
  change (singular n).map (TopCat.ofHom (Chains.incl U)) (cls U n z) +
    (singular n).map (TopCat.ofHom (Chains.incl W)) (cls W n w) = cls X n v.val.1.1
  rw [← cls_map,← cls_map]
  exact (map_add (cls X n) _ _).symm.trans (congrArg (cls X n) (Subtype.ext ee))

theorem cover (hu : IsOpen U) (hw : IsOpen W) (h : ∀ x, x ∈ U ∨ x ∈ W)
    (ha : FiniteType U) (hb : FiniteType W) (hc : FiniteType ↥(U ∩ W)) : FiniteType X := by
  intro n
  let _ := ha n
  let _ := hb n
  let _ := hc n.pred
  exact Extension.joint (join U W n) (fullClass U W n) (seamClass U W n)
    (cut_surjective U W n hu hw h) (joins U W n)

end IntegralChains

end SharpPeriods.RelativeBetti
