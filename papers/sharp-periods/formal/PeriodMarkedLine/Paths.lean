module

public import PeriodMarkedLine.Basic
public import PeriodPathHomology
public import PeriodPuncturePeriods.Annulus

@[expose] public section

/-!
# Geometric cycles of a marked affine line
-/

noncomputable section

namespace SharpPeriods.MarkedLine

open Set Function CategoryTheory
set_option autoImplicit false

variable {n m : ℕ} (a : Fin n → ℂ) (b : Fin (m+1) → ℂ)

open PathCocycles (Arc)
open PuncturePeriods (Radius turn)
variable {a b} (h : Distinct a b)
abbrev Index (n m : ℕ) := Fin m ⊕ Fin n
abbrev H (a : Fin n → ℂ) (b : Fin (m+1) → ℂ) (R : Type) [CommRing R] :=
  PathHomology.H (pair a b) R

theorem marked : PathHomology.marked (pair a b) = marks a b := by
  ext z
  exact ⟨fun ⟨u,e⟩ => e ▸ u.2,fun p => ⟨⟨z,p⟩,rfl⟩⟩

structure Cuts where
  rays : ∀ j : Fin m,Path (h.mark 0) (h.mark j.succ)
  radius : ∀ i : Fin n,Radius a i

def cuts : Cuts h := by
  let _ := PuncturePeriods.connected a
  exact ⟨fun j => PathConnectedSpace.somePath _ _,fun i => (PuncturePeriods.radius a h.poles i zero_lt_one).choose⟩

namespace Cuts
variable {h} (s : Cuts h)

def arc : Index n m → Arc (Line a)
  | .inl j => (s.rays j).toContinuousMap
  | .inr i => (s.radius i).loop

theorem returns (i : Index n m) : PathHomology.Returns (pair a b) (s.arc i) := by
  cases i with
  | inr i => exact .inl (s.radius i).returns
  | inl j =>
    right
    rw [marked]
    change s.rays j 0∈marks a b ∧ s.rays j 1∈marks a b
    rw [(s.rays j).source,(s.rays j).target]
    exact ⟨h.member _,h.member _⟩

def cycle (R : Type) [CommRing R] (i : Index n m) : H a b R :=
  PathHomology.path (pair a b) R (s.arc i) (s.returns i)

theorem integer (i : Index n m) :
    RelativeBetti.inc (pair a b) 1 (s.cycle ℤ i)=s.cycle ℂ i := PathHomology.integer _ _ _

end Cuts


end SharpPeriods.MarkedLine
