module

public import PeriodCoherent.Pieces
public import PeriodKoszul.Clearing

@[expose] public section

/-!
# Fixed-degree sections on intersections of standard projective charts
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul MvPolynomial

variable {ι A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [Module (Poly ι A) M] [IsScalarTower A (Poly ι A) M]

abbrev mon (A : Type*) [CommRing A] (S : Finset ι) := prodAt (X : ι → Poly ι A) S

def weightAt (c : ℤ) (k : ℕ) (S : Finset ι) := c + (k : ℤ) * S.card

namespace Pieces

variable (W : Pieces ι A M) (c : ℤ) (S : Finset ι)

def stage (k : ℕ) : Submodule A (Away.Loc (mon A S) M) :=
  (W.piece (weightAt c k S)).map ((Away.fraction M (mon A S) k).restrictScalars A)

omit [IsScalarTower A (Poly ι A) M] in
theorem raise {k : ℕ} {x : M} (hx : x ∈ W.piece (weightAt c k S)) (t : ℕ) :
    mon A S ^ t • x ∈ W.piece (weightAt c (k+t) S) := by
  rw [show weightAt c (k+t) S = (↑(t*S.card) : ℤ) + weightAt c k S by
    unfold weightAt
    push_cast
    ring]
  exact W.mul (prod_forms S t) hx

theorem stage_mono : Monotone (W.stage c S) := by
  intro k t h _ hx
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_,W.raise c S hx u,Away.shift (mon A S) k u x⟩

def localPiece : Submodule A (Away.Loc (mon A S) M) := ⨆ k, W.stage c S k

theorem mem_local {v : Away.Loc (mon A S) M} : v ∈ W.localPiece c S ↔
    ∃ k x, x ∈ W.piece (weightAt c k S) ∧ Away.fraction M (mon A S) k x = v :=
  Submodule.mem_iSup_of_directed _ (W.stage_mono c S).directed_le

theorem represent {v : Away.Loc (mon A S) M} (hv : v ∈ W.localPiece c S) :
    ∃ k, ∀ l, k ≤ l → ∃ x, x ∈ W.piece (weightAt c l S) ∧ Away.fraction M (mon A S) l x = v := by
  obtain ⟨k,x,hx,he⟩ := (W.mem_local c S).mp hv
  exact ⟨k,fun _ h => W.stage_mono c S h ⟨x,hx,he⟩⟩

end Pieces

end SharpPeriods.Coherent
