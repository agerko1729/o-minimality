module

public import PeriodRelativeBettiComplex.Object
public import PeriodRelativeBettiComplex.Descent

@[expose] public section

/-!
# Descent comparisons for a bisimplicial space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

structure Double where
  row : ℕ → Object
  face : ∀ n, Fin (n+1) → (row (n+1)).Hom (row n)
  law : ∀ n (i j : Fin (n+1)), i ≤ j → ∀ t x, (face n i).app t ((face (n+1) j.succ).app t x) =
    (face n j).app t ((face (n+1) i.castSucc).app t x)

namespace Double

variable (D : Double)

abbrev col (t : ℕ) : Object where
  X n := (D.row n).X t
  face n i := (D.face n i).app t
  law n i j h := D.law n i j h t

abbrev grid : Grid where
  rows i := (D.row i).rows
  step i := {
    atRow := fun j => (D.col j).rows.step i
    law := fun j x => (alternate_natural ((D.row (i+1)).rows.step j) ((D.row i).rows.step j)
      (fun l a => ((D.face i l).rows.law j a).symm) x).symm }
  square i j := (D.col j).rows.square i

theorem step (i : ℕ) : (D.grid.step i).map = alternating (fun j => (D.face i j).map) := by
  apply Map.ext
  intro x
  funext t
  change alternating (fun j => send ((D.face i j).app t)) (x t) = _
  rw [alternate,alternate,Finset.sum_apply]
  rfl

variable (h : ∀ i, (D.col i).Exact)

include h

theorem base (he : ∀ i, (D.row (i+1)).Exact) : (D.row 0).Exact := D.grid.base h he

theorem descent (f : ∀ i, (D.row 1).Hom (D.row (i+1)))
    (h₀ : ∀ t x, (f 0).app t x = x)
    (h₁ : ∀ i j t x, (D.face (i+1) j).app t ((f (i+1)).app t x) = (f i).app t x)
    (hf : ∀ i, (f i).map.Quasi) : (D.face 0 0).map.Quasi := by
  have he i j x : (D.face (i+1) j).map ((f (i+1)).map x) = (f i).map x := by
    funext t
    change send _ (send _ _) = send _ _
    rw [← Map.comp_apply,← send_comp,show ((D.face (i+1) j).app t).comp ((f (i+1)).app t) =
      (f i).app t from ContinuousMap.ext (h₁ i j t)]
  let a : (constant (D.row 1).chains).tail.Hom D.grid.outer.tail := {
    atRow := fun i => (f i).map
    law := fun i x => by
      change (D.grid.step (i+1)).map ((f (i+1)).map x) = _
      rw [step]
      exact alternate_natural (f (i+1)).map (f i).map (he i) x }
  have hu : ∀ x, a.atRow 0 x = x := by
    intro x
    funext t
    change send ((f 0).app t) _ = _
    rw [show (f 0).app t = ContinuousMap.id _ from ContinuousMap.ext (h₀ t),send_id]
    rfl
  have h' := D.grid.descent h a hf hu
  rw [step,show alternating (fun j => (D.face 0 j).map) = (D.face 0 0).map from
    Map.ext fun x => alternate_one _ x] at h'
  exact h'

end Double

end SharpPeriods.Hyperdescent
