module

public import PeriodCech.Fraction

@[expose] public section

/-!
# Openness and continuity from compatible fractions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Boxes Topology Filter
open scoped Topology

variable {n p : ℕ} {X : Set (RealSpace n)} {Y : Set (RealSpace p)}

/-- A morphism on an open subset described by finitely many
compatible tuples of fractions. -/
structure RegularMap (X : Set (RealSpace n)) (Y : Set (RealSpace p)) where
  count : ℕ
  piece : Fin count → Fraction n p
  landing : ∀ i x, x ∈ X → x ∈ (piece i).window → (piece i).value x ∈ Y
  agrees : ∀ i j x, x ∈ X → x ∈ (piece i).window → x ∈ (piece j).window →
    (piece i).value x = (piece j).value x

namespace RegularMap

variable (R : RegularMap X Y)

def relation (x : X) (y : Y) := ∃ i, x.val ∈ (R.piece i).window ∧ (R.piece i).value x.val = y.val

theorem opened : IsOpen {x | ∃ y, R.relation x y} := by
  have he : {x | ∃ y, R.relation x y} =
      ⋃ i, (Subtype.val : X → _) ⁻¹' (R.piece i).window := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨y,i,h,_⟩; exact ⟨i,h⟩
    rintro ⟨i,h⟩
    exact ⟨⟨_,R.landing i _ x.2 h⟩,i,h,rfl⟩
  rw [he]
  exact isOpen_iUnion (fun i => (R.piece i).opened.preimage continuous_subtype_val)

theorem unique {x : X} {y z : Y} (h : R.relation x y) (h' : R.relation x z) : y = z := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨j,hj,hf⟩ := h'
  exact Subtype.ext (he.symm.trans ((R.agrees _ _ _ x.2 hi hj).trans hf))

/-- Any lift through these fractions is continuous. -/
theorem continuous {T : Type} [TopologicalSpace T] {s : T → X} {t : T → Y}
    (hs : Continuous s) (ht : ∀ x, R.relation (s x) (t x)) : Continuous t := by
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  refine continuous_iff_continuousAt.mpr (fun x => ?_)
  obtain ⟨i,hi,_⟩ := ht x
  have hu := continuous_subtype_val.comp hs
  refine (((R.piece i).continuous hi).comp_of_eq hu.continuousAt rfl).congr_of_eventuallyEq ?_
  filter_upwards [((R.piece i).opened.preimage hu).mem_nhds hi] with z hz
  obtain ⟨j,hj,he⟩ := ht z
  exact he.symm.trans (R.agrees _ _ _ (s z).2 hj hz)

end RegularMap
end SharpPeriods.Cech
