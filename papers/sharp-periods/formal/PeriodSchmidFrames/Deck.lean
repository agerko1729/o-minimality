module

public import PeriodSchmidFrames.Grading
public import PeriodSchmidPure.Theorem

@[expose] public section

/-!
# The induced deck operator is an isometry and intertwines all projections
-/

noncomputable section

namespace SharpPeriods.SchmidFrames

open Set Function Matrix Filter
open Exponential (Mat)
open Hodge (Vec upper CoverFrame)
open scoped Classical ComplexOrder Matrix.Norms.Operator Topology
set_option autoImplicit false

variable {X : Type*} {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {R : ℕ} {M : Mat R} (Y : CoverFrame V M)

variable [TopologicalSpace X] {A : Hodge.Germs V} {test : (ℂ → X) → ℂ → Prop} {l r : ℕ}
  (F : Hodge.Variation A test l) (i : Fin l) {L U : Submodule ℂ (Vec R)} (B : SchmidCoordinates.Frame L U r)

namespace Moving
variable {Y F i} (h : Moving Y F i (L := L) (U := U)) {z : ℂ}

include h
theorem step_shift (hz : z∈upper) (j : ℕ) (v : Vec r) :
    lift Y B z v∈(F.fibre _).step i j ↔ lift Y B (z+1) (B.matrix M.mulVecLin *ᵥ v)∈(F.fibre _).step i j :=
  (iff_of_eq (Y.shift_apply (fun x w => w∈(F.fibre x).step i j) hz (B.s v)).symm).trans
    ((F.fibre _).mem_iff i (h.difference B hz v) j)

theorem isometry : (B.matrix M.mulVecLin)ᴴ*h.Q B*B.matrix M.mulVecLin=h.Q B := by
  apply Hodge.gram_ext
  intro v w
  let z := Complex.I
  have t : z∈upper := Hodge.i_upper
  have k (x) := (h.high _ (Hodge.shift_upper t) _).mp (h.stable t _ (B.mem x))
  rw [Hodge.gram_conj,h.inner_eq B (Hodge.shift_upper t),h.inner_eq B t]
  exact ((F.fibre _).descends i _ _ _ _ (k v) (k w) (h.difference B t v) (h.difference B t w)).symm.trans
    (Y.shift_pair (fun x => (F.fibre x).form i) t (B.s v) (B.s w))

theorem equivariant (hz : z∈upper) (j : ℕ) (t : j≤F.depth i) :
    B.matrix M.mulVecLin*h.P B j z=h.P B j (z+1)*B.matrix M.mulVecLin := by
  have a := h.polarized B hz
  have b := h.polarized B (Hodge.shift_upper hz)
  have v := t.trans (Nat.le_succ _)
  apply Hodge.intertwine (h.pure B).unit (h.isometry B) (a.orth _ v) (b.orth _ v)
    (a.nested _ _ le_rfl v) (b.nested _ _ le_rfl v)
  intro x
  rw [h.space B hz v,h.space B (Hodge.shift_upper hz) v]
  exact h.step_shift B hz j x

theorem deck {N : Mat r} (hN : NormedSpace.exp N=B.matrix M.mulVecLin) :
    SchmidPure.Deck (h.pure B).flag N := by
  refine ⟨?_,fun z hz j hj => ?_⟩
  · rw [hN]
    exact h.isometry B
  rw [hN]
  exact h.equivariant B hz j hj

end Moving


end SharpPeriods.SchmidFrames
