module

public import PeriodMarkedLattice.Coordinates

@[expose] public section

/-!
# Freeness in a logarithmic frame adapted to both filtrations
-/

noncomputable section

namespace SharpPeriods.MarkedLattice

open Set Function Filter BoundaryLattice BoundaryPull CurveTest CurveTest.DiscGerm
open SharpPeriods.Lattice (Row)
open scoped Topology Classical CurveTest CurveTest.DiscGerm
set_option autoImplicit false

variable {r l m n : ℕ}


theorem mask (a : Set (Fin r)) (v : Row O r) :
    restrict K a (embed r v)=embed r (restrict O a v) := by
  funext i
  change (if i∈a then inc (v i) else 0)=inc (if i∈a then v i else 0)
  split <;> simp

theorem stable (a : Set (Fin r)) : MapsTo (restrict K a) (standard r) (standard r) := by
  rintro _ ⟨v,rfl⟩
  exact ⟨restrict O a v,(mask a v).symm⟩

variable (d : ℤ → Set (Fin r)) (w : Fin (l+1) → Set (Fin r))

theorem strict (h : Monotone (band K ∘ w)) :
    Strict (standard r) (band K ∘ d) (band K ∘ w) := by
  have : Module.Finite O (standard r) := Module.Finite.range (embed r)
  refine BoundaryFlag.regular_split (inclusion (standard r)) _ _ h Subtype.val_injective ?_
  intro i
  let b := restrict K (w i)
  let v := (b.restrictScalars O).restrict (stable (w i))
  exact ⟨v,b,fun _ => rfl,projects K (w i) d⟩

/-- An adapted logarithmic frame suffices. The coordinate projections
need not commute with the connection. -/
theorem criterion (h : BoundaryFlag.Flags (band K ∘ d) (band K ∘ w))
    (A : Sq O r) (hn : IsNilpotent (A.map HolomorphicGerm.origin)) :
    Nil (A.map inc) (standard r) ∧ Strict (standard r) (band K ∘ d) (band K ∘ w) ∧
    Covered (A.map inc) (band K ∘ d) (band K ∘ w) ∧
    ∀ q : Change,Check q (A.map inc) (band K ∘ d) (band K ∘ w) := by
  have a : Nil (A.map inc) (standard r) := (normal_iff A _).mpr (nil_labels hn)
  have b := strict d w h.2.1
  refine ⟨a,b,(already h a).mpr b,fun q => ?_⟩
  obtain ⟨Q,k,s⟩ := a.change q
  exact ⟨Q,k,(s _ _ h).mp b⟩


end SharpPeriods.MarkedLattice
