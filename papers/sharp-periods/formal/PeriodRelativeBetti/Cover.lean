module

public import PeriodRelativeBetti.Homology
public import PeriodRelativeBetti.Extension
public import PeriodRelativeBetti.Coefficient

@[expose] public section

/-!
# Integral cycles subordinate to a cover by two open sets
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open Set CategoryTheory Cycles
open scoped Classical

namespace IntegralChains

variable {X : Type} [TopologicalSpace X] (U W : Set X) (n : ℕ)

abbrev enter (U : Set X) (n : ℕ) : Chain U n →ₗ[ℤ] Chain X n := mapping (Chains.incl U) n

def includeMap {A B : Set X} (h : A ⊆ B) : C(↥A,↥B) :=
  ⟨fun x => ⟨x.val,h x.2⟩,continuous_subtype_val.subtype_mk _⟩

theorem nest (h : U ⊆ W) (c : Chain U n) :
    enter W n (mapping (includeMap h) n c) = enter U n c := by
  apply injective
  rw [mapping_eq,mapping_eq,mapping_eq,← Chains.mapping_comp]
  rfl

theorem enter_inj : Function.Injective (enter U n) :=
  mapping_injective (Chains.incl U) Subtype.val_injective n

theorem intersection {c : Chain X n} (hu : c ∈ (enter U n).range) (hv : c ∈ (enter W n).range) :
    c ∈ (enter (U ∩ W) n).range := by
  rw [mapping_range] at hu hv ⊢
  exact fun _ h x => ⟨hu h x,hv h x⟩

theorem lower_closed (c : Chain X n) : down X n c ∈ closed X n.pred := by
  cases n with
  | zero => exact Submodule.zero_mem _
  | succ n => exact boundary_closed c

theorem enter_closed (v : Chain U n) : enter U n v ∈ closed X n ↔ v ∈ closed U n := by
  change down X n _ = 0 ↔ down U n _ = 0
  rw [mapping_down,← (enter U _).map_zero,(enter_inj U _).eq_iff]

/-- A cut cycle together with its common boundary on the overlap. -/
abbrev source := (closed X n × closed ↥(U ∩ W) n.pred) × (Chain U n × Chain W n)

def cuts : Submodule ℤ (source U W n) where
  carrier := {s | s.1.1.val = enter U n s.2.1 + enter W n s.2.2 ∧
    down X n (enter U n s.2.1) = enter (U ∩ W) n.pred s.1.2.val}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha,ka⟩ ⟨hb,kb⟩
    simp only [Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,Submodule.coe_add,ha,hb,map_add,ka,kb,and_true]
    abel
  smul_mem' := by
    rintro r a ⟨ha,ka⟩
    simp [ha,ka,smul_add]

def fullClass : cuts U W n →ₗ[ℤ] H X n := asLinear {
  toFun := fun v => cls X n v.val.1.1
  map_zero' := map_zero _
  map_add' := fun _ _ => map_add _ _ _ }

def seamClass : cuts U W n →ₗ[ℤ] H ↥(U ∩ W) n.pred := asLinear {
  toFun := fun v => cls _ _ v.val.1.2
  map_zero' := map_zero _
  map_add' := fun _ _ => map_add _ _ _ }

theorem cut_surjective (hu : IsOpen U) (hw : IsOpen W) (h : ∀ x, x ∈ U ∨ x ∈ W) :
    Function.Surjective (fullClass U W n) := by
  intro x
  obtain ⟨c,rfl⟩ := onto n x
  obtain ⟨a,b,d,hd⟩ := split hu hw h c
  let z := c - (⟨_,boundary_closed d⟩ : closed X n)
  have he : z.val = enter U n a + enter W n b := by
    change c.val - boundary X n d = _
    rw [hd,sub_sub_cancel]
  have hab : down X n (enter U n a) = -down X n (enter W n b) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← map_add,← he]
    exact z.2
  have ha : down X n (enter U n a) ∈ (enter U n.pred).range := ⟨_,(mapping_down _ _ _).symm⟩
  have hb : down X n (enter U n a) ∈ (enter W n.pred).range := by
    rw [hab,mapping_down]
    exact Submodule.neg_mem _ ⟨_,rfl⟩
  obtain ⟨v,hv⟩ := intersection U W _ ha hb
  have hz : v ∈ closed ↥(U ∩ W) n.pred := (enter_closed _ _ v).mp (hv.symm ▸ lower_closed n _)
  refine ⟨⟨((z,⟨v,hz⟩),a,b),he,hv.symm⟩,?_⟩
  change cls X n z = cls X n c
  apply Eq.symm
  rw [cls_eq,he]
  exact ⟨d,hd⟩

end IntegralChains

end SharpPeriods.RelativeBetti
