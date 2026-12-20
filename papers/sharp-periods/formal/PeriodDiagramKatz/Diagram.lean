module

public import PeriodDiagramKatz.Grade

@[expose] public section

/-!
# Global nilpotence for the full Gauss–Manin connection of a finite diagram
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.DiagramKatz

open SharpPeriods.Lattice Descent Horizontal.Principal Mixed

open Cartan

variable {K J : Type} [Field K] [Fintype J] {I R : J → Type} [∀ j, Fintype (I j)]
  [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {B : Index J} {n : ℕ} {D : Calculus K (Fin n)}
  {T : Data B (total (Fin n) I) R} (h : T.Absolute D)

variable {d : ℕ} [Algebra (FunctionField n) K]
  (F : Descent.Basis (FunctionField n) K d) (hD : Extends D ordinary)

include F hD in
/-- An affine-node criterion valid for arbitrary adapted diagrams,
including logarithmic frames. -/
theorem diagram (hn : ∀ j, Global (node h j).connection) :
    Global h.connection := by
  let E := fun k => (stable h k).connection
  have start : Global (E B.levels) := by
    have he (y : (classes h B.levels).range) : y = 0 := by
      obtain ⟨x,hx⟩ := y.property
      have hz : x = 0 := Subtype.ext (funext fun j => x.property.2 j (B.degree j).isLt)
      rw [hz,map_zero] at hx
      exact Subtype.ext hx.symm
    have : Subsingleton (classes h B.levels).range := ⟨fun x y => (he x).trans (he y).symm⟩
    exact zero (E B.levels)
  have next (k) (hk : Global (E (k+1))) : Global (E k) := by
    have hh : Global (diagonal h k) := product F hD _ (fun j : Level B k => hn j.val)
    exact step F hD (classes h k) (grade h k) (stable h (k+1)) (stable h k)
      (simultaneous h k) (advance h k) hk hh
  have hz : Global (E 0) := Nat.decreasingInduction (motive := fun k _ => Global (E k))
    (fun k _ ih => next k ih) start (Nat.zero_le B.levels)
  refine image F hD (stable h 0).inclusion ?_ hz
  intro y
  obtain ⟨v,hv,ev⟩ := h.groups.rep_exists y
  exact ⟨⟨y,⟨⟨v,hv,fun _ a => (Nat.not_lt_zero _ a).elim⟩,ev⟩⟩,rfl⟩

include F hD in
theorem subquotient {M : Type} [AddCommGroup M] [Module K M] {A : Connection D M}
    (S : Gauss.Subquotient h.connection A) (hn : ∀ j, Global (node h j).connection) : Global A :=
  Global.subquotient F hD S (diagram h F hD hn)

end SharpPeriods.DiagramKatz
