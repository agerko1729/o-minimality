module

public import PeriodRelativeBettiLocalSystem.Fields

@[expose] public section

/-!
# Evaluation of germs of flat rational fields
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LocalSystem

open scoped BigOperators

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)
variable {U W : Opens S} {x : S}

abbrev stalk (x : S) := (fields F k).stalk x
abbrev germ (h : x ∈ U) : sections F k U →ₗ[ℚ] stalk F k x := ((fields F k).germ U x h).hom

theorem repr (v : stalk F k x) : ∃ U : Opens S, ∃ h : x ∈ U, ∃ s : sections F k U, germ F k h s = v :=
  (fields F k).exists_germ_eq v

theorem germ_res (h : W ≤ U) (s : sections F k U) (hx : x ∈ W) :
    germ F k hx (res F k h s) = germ F k (h hx) s :=
  (fields F k).germ_res_apply (homOfLE h) x hx s

theorem equal_germs (hu : x ∈ U) (hw : x ∈ W) (u : sections F k U) (w : sections F k W) :
    germ F k hu u = germ F k hw w ↔ (F.rule k).germ hu u.val = (F.rule k).germ hw w.val := by
  constructor
  · intro h
    obtain ⟨O,ho,a,b,he⟩ := (fields F k).germ_eq x hu hw u w h
    apply (F.rule k).presheaf.germ_ext O ho a b
    exact congrArg Subtype.val he
  intro h
  obtain ⟨O,ho,a,b,he⟩ := (F.rule k).presheaf.germ_eq x hu hw u.val w.val h
  apply (fields F k).germ_ext O ho a b
  exact Subtype.ext he

def read (v : stalk F k x) : values F k x :=
  value F k (repr F k v).choose_spec.choose (repr F k v).choose_spec.choose_spec.choose

theorem read_germ (h : x ∈ U) (s : sections F k U) : read F k (germ F k h s) = value F k h s := by
  apply Subtype.ext
  have he := (equal_germs F k _ h _ s).mp (repr F k (germ F k h s)).choose_spec.choose_spec.choose_spec
  exact (((F.rule k).equal_germs _ h _ s.val).mp he).self_of_nhds

def evaluate (x : S) : stalk F k x →ₗ[ℚ] values F k x where
  toFun := read F k
  map_add' v w := by
    obtain ⟨U,hu,s,rfl⟩ := repr F k v
    obtain ⟨W,hw,t,rfl⟩ := repr F k w
    have h : x ∈ U ⊓ W := ⟨hu,hw⟩
    rw [← germ_res F k inf_le_left s h,← germ_res F k inf_le_right t h,← map_add,
      read_germ,read_germ,read_germ,map_add]
  map_smul' c v := by
    obtain ⟨U,hu,s,rfl⟩ := repr F k v
    rw [← map_smul,read_germ,read_germ,map_smul]
    rfl

theorem injective (x : S) (h : (F.rule k).System) : Function.Injective (evaluate F k x) := by
  intro a b he
  obtain ⟨U,hu,s,rfl⟩ := repr F k a
  obtain ⟨W,hw,t,rfl⟩ := repr F k b
  apply (equal_germs F k hu hw s t).mpr
  apply (h.bijective x).1
  change (F.rule k).value _ = (F.rule k).value _
  rw [(F.rule k).value_germ,(F.rule k).value_germ]
  exact congrArg Subtype.val ((read_germ F k hu s).symm.trans (he.trans (read_germ F k hw t)))

end SharpPeriods.RelativeBetti.LocalSystem
