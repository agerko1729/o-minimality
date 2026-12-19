module

public import PeriodCriterion.Estimate
public import SharpLN.ChartTables
public import SharpPfaffian.Extension.Criterion

@[expose] public section

/-!
# Retaining the list costs in the filtration of sharp tables
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation Arity Extension Set AnnularRecursion

variable {C : Family} {g e : ℕ → ℕ}

theorem max_mono (f : ℕ → ℕ) : Monotone (runningMax f) :=
  monotone_nat_of_le_succ fun _ => le_max_right _ _

theorem ZeroBound.max (he : ZeroBound C e) : ZeroBound C (runningMax e) :=
  fun F hF n m P b r hP hb hr d p hd => (he F hF n m P b r hP hb hr d p hd).trans
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) (le_runningMax _ le_rfl)))

def majorant (g : ℕ → ℕ) (F : ℕ) := 5*F+2*g F+1

theorem majorant_pr (pg : Primrec g) : Primrec (majorant g) :=
  Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .id)
    (Primrec.nat_mul.comp (.const _) pg))

def tableRate (g e : ℕ → ℕ) := runningMax (stateBudget e ∘ majorant g)

theorem tableRate_pr (pg : Primrec g) (pe : Primrec e) : Primrec (tableRate g e) :=
  runningMax_primrec ((stateBudget_primrec pe).comp (majorant_pr pg))

theorem charges (hg : DegreeBound C g) (src : SourceEstimate (ListBlocks C) e) (he : Monotone e) :
    Charges (Graphs C) (ListBlocks C) (tableRate g e) (tableRate g e) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ _ _ _ h; cases h; exact le_max_left _ _
  · rintro _ _ _ h; cases h
  intro m X F D h _
  cases h with
  | @graph n k A hA =>
    let B := majorant g A.format
    have hn : n+k ≤ A.blockFormat := by unfold Entry.blockFormat Entry.format; omega
    have hp : 1 ≤ A.blockFormat := by unfold Entry.blockFormat Entry.width; omega
    have hb : A.blockFormat ≤ B := by
      have h₁ : A.degree ≤ g A.format := hg _ _ A hA
      have h₂ : n ≤ A.format := by unfold Entry.format; omega
      unfold Entry.blockFormat Entry.width B majorant
      omega
    have hd : A.width ≤ B := (Nat.le_add_left _ _).trans hb
    have hs := src.open_block A.levels hn hp (ListBlocks.graph A hA) A.relatively_closed
    have hD : atomDegree e A.blockFormat (1+A.width) ≤ (B+3)^atomExponent e B :=
      ((atom_degree _ _ _).trans (Nat.pow_le_pow_left (show 1+A.width+2 ≤ B+3 by omega) _)).trans
        (Nat.pow_le_pow_right (by omega) (atomExponent_mono he hb))
    have hh : stateBudget e B ≤ tableRate g e A.format :=
      le_runningMax (stateBudget e ∘ majorant g) le_rfl
    have hf : 2*atomDegree e A.blockFormat (1+A.width) ≤ tableRate g e A.format := by
      unfold stateBudget at hh
      omega
    refine table_mono hs ?_ (hf.trans ((Nat.le_succ _).trans (index_le_power (by omega) _)))
    unfold stateBudget at hh
    omega

end SharpPeriods.Criterion
