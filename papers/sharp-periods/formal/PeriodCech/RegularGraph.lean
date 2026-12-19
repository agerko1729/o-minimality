module

public import PeriodCech.RegularMap

@[expose] public section

/-!
# Uniform sign budgets for graphs of regular maps
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Boxes Triangulating Size
open Volumes hiding Fits

namespace RegularMap

variable {n p N j : ℕ} {X : Set (RealSpace n)} {Y : Set (RealSpace p)}
  (R : RegularMap X Y)

def graph : Set (RealSpace (n+p)) := {z | ∃ x y, R.relation x y ∧ x.val = initial z ∧ y.val = suffix z}

theorem graph_iff (z : RealSpace (n+p)) : z ∈ R.graph ↔
    initial z ∈ X ∧ ∃ i, initial z ∈ (R.piece i).window ∧ (R.piece i).value (initial z) = suffix z := by
  constructor
  · rintro ⟨x,y,⟨i,hv,hu⟩,hx,hy⟩
    rw [← hx,← hy]
    exact ⟨x.2,i,hv,hu⟩
  rintro ⟨hx,i,hi,he⟩
  exact ⟨⟨initial z,hx⟩,⟨_,R.landing i _ hx hi⟩,⟨i,hi,rfl⟩,rfl,he⟩

structure Bounded (N j : ℕ) : Prop where
  count : Fits N j R.count
  fractions : ∀ i, (R.piece i).Bounded (height N j)

theorem tests (h : R.Bounded N j) (hX : Low N j (· ∈ X)) : Low N (j+5) (· ∈ R.graph) := by
  have hc : Fits N (j+3) (Fintype.card (Fin R.count)) := by
    rw [Fintype.card_fin]
    exact h.count.widen (by omega)
  have hg := Low.any hc (fun i => (R.piece i).tests (h.fractions i) (fits_height N j))
  have ht := (hX.copy (Copy.left n p)).widen (show j ≤ j+4 by omega)
  exact (ht.both hg).iff (fun z => (R.graph_iff z).symm)

end RegularMap
end SharpPeriods.Cech
