module

public import PeriodMixedStrictness.Range

@[expose] public section

/-!
# The algebraic induced filtration commutes with passage to every complex fiber
-/

noncomputable section

open Set Function Module
open scoped Classical

namespace SharpPeriods.MixedStrictness

open CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison
open scoped AlgebraicGeometry Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)

open Hodge.Decomposition MixedComparison
variable {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth)
  (t : Graded D.identify B) (x : Schemes.Point S) (i : Fin l)

abbrev W (j : Fin (l+1)) := (B.W j).space D.identify x
abbrev F (p : ℤ) := (B.G p).space D.identify x
abbrev index (p : ℤ) := level (depth i) (B.shift i) p

include t

theorem lift_all (p : ℤ) (j : Fin (l+1)) : Joint D (B.W j) (B.G p) x := by
  induction j using Fin.reverseInduction with
  | last => exact start _ _ _ _ t.last
  | cast j ih => exact descend (all_steps D B t j p) ih (B.increases j)

theorem fiber (p : ℤ) :
    (B.H i (index D B i p)).space D.identify x = W D B x i.castSucc ⊔ (W D B x i.succ ⊓ F D B x p) :=
  induced (all_steps D B t i p) (lift_all D B t x p i.succ)

theorem quotient_step (p : ℤ) (v : W D B x i.succ) :
    v.val ∈ W D B x i.castSucc ⊔ (W D B x i.succ ⊓ F D B x p) ↔
      (sub D.identify B x i).mkQ v ∈ (t.H x i).pure.tail (index D B i p) := by
  rw [← fiber D B t]
  exact t.induced x i _ (level_le _ _ _) v

theorem exhaustive : ∃ p, F D B x p = ⊤ := by
  obtain ⟨p,hp⟩ := (finite_range B.shift).bddBelow
  have h (i : Fin (l+1)) : W D B x i ≤ F D B x p := by
    induction i using Fin.induction with
    | zero => exact (t.first x).le.trans bot_le
    | succ i ih =>
      have ht := hp (mem_range_self i)
      have e := fiber D B t x i p
      rw [show index D B i p = 0 by unfold index level; omega,initial D B t] at e
      exact e.le.trans (sup_le ih inf_le_right)
  exact ⟨p,top_unique ((t.last x).ge.trans (h (Fin.last l)))⟩

theorem separated : ∃ p, F D B x p = ⊥ := by
  obtain ⟨p,hp⟩ := (finite_range (fun i => B.shift i + depth i + 1)).bddAbove
  have h (i : Fin (l+1)) : F D B x p ≤ W D B x i := by
    induction i using Fin.reverseInduction with
    | last => exact le_top.trans (t.last x).ge
    | cast i ih =>
      have ht : B.shift i + depth i + 1 ≤ p := hp (mem_range_self i)
      have e := fiber D B t x i p
      rw [show index D B i p = depth i+1 by unfold index level; omega,final_step D B t] at e
      exact ((le_inf ih le_rfl).trans le_sup_right).trans e.ge
  exact ⟨p,bot_unique ((h 0).trans (t.first x).le)⟩

end SharpPeriods.MixedStrictness
