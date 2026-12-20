module

public import PeriodHypercover.Factor
public import PeriodRelativeBettiNerve.Nerve

@[expose] public section

/-!
# Duplication, omission, and the vertices of a prism
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Hypercover

variable {n : ℕ}

def skip (j : Fin (n+1)) : Arrow n (n+1) :=
  ⟨j.succAbove,(Fin.strictMono_succAbove j).monotone⟩

def twice (i : Fin n) : Arrow (n+1) n where
  toFun j := ⟨if j.val ≤ i.val then j.val else j.val-1,by split <;> omega⟩
  monotone' := by
    intro a b h
    change (if a.val ≤ i.val then a.val else a.val-1) ≤ (if b.val ≤ i.val then b.val else b.val-1)
    split_ifs <;> omega

def bright (i : Fin n) (j : Fin (n+1)) : Prop := i.val < j.val

theorem skip_val (i : Fin (n+1)) (j : Fin n) :
    (skip i j).val = if j.val < i.val then j.val else j.val+1 := by
  change (i.succAbove j).val = _
  simp only [Fin.succAbove,Fin.lt_def,Fin.val_castSucc]
  split <;> rfl

theorem twice_val (i : Fin n) (j : Fin (n+1)) :
    (twice i j).val = if j.val ≤ i.val then j.val else j.val-1 := rfl

theorem skip_skip (i j : Fin (n+1)) (h : i ≤ j) :
    (skip j.succ).comp (skip i) = (skip i.castSucc).comp (skip j) :=
  DFunLike.ext _ _ (omissions i j h)

theorem arrow_apply {i j k} (u : Arrow i j) (v : Arrow j k) (a : Fin i) : v.comp u a = v (u a) := rfl

theorem arrow_id (a : Fin n) : (OrderHom.id : Arrow n n) a = a := rfl

theorem firstCut :
    (twice (0 : Fin (n+1))).comp (skip 0) = OrderHom.id ∧
      bright (0 : Fin (n+1)) ∘ skip 0 = (fun _ => True) := by
  constructor
  · apply DFunLike.ext _ _
    intro z
    apply Fin.ext
    simp [arrow_apply,arrow_id,twice_val,skip_val]
  funext z
  simp [bright,skip_val]

theorem lastCut :
    (twice (Fin.last n)).comp (skip (Fin.last (n+1))) = OrderHom.id ∧
      bright (Fin.last n) ∘ skip (Fin.last (n+1)) = (fun _ => False) := by
  constructor
  · apply DFunLike.ext _ _
    intro z
    apply Fin.ext
    simp only [arrow_apply,arrow_id,twice_val,skip_val,Fin.val_last]
    split_ifs <;> omega
  funext z
  simp only [Function.comp_apply,bright,skip_val,Fin.val_last]
  apply propext
  split_ifs <;> simp_all
  omega

theorem leftCut (i j : Fin n) (h : i ≤ j) :
    (twice j.succ).comp (skip i.castSucc.castSucc) = (skip i.castSucc).comp (twice j) ∧
      bright j.succ ∘ skip i.castSucc.castSucc = bright j := by
  constructor
  · apply DFunLike.ext _ _
    intro z
    apply Fin.ext
    simp only [arrow_apply,twice_val,skip_val,Fin.val_succ,Fin.val_castSucc]
    split_ifs <;> omega
  funext z
  apply propext
  simp only [Function.comp_apply,bright,skip_val,Fin.val_succ,Fin.val_castSucc]
  split_ifs <;> omega

theorem rightCut (i j : Fin n) (h : i ≤ j) :
    (twice i.castSucc).comp (skip j.succ.succ) = (skip j.succ).comp (twice i) ∧
      bright i.castSucc ∘ skip j.succ.succ = bright i := by
  constructor
  · apply DFunLike.ext _ _
    intro z
    apply Fin.ext
    simp only [arrow_apply,twice_val,skip_val,Fin.val_succ,Fin.val_castSucc]
    split_ifs <;> omega
  funext z
  apply propext
  simp only [Function.comp_apply,bright,skip_val,Fin.val_succ,Fin.val_castSucc]
  split_ifs <;> omega

theorem middleCut (i : Fin n) :
    (twice i.succ).comp (skip i.succ.castSucc) = (twice i.castSucc).comp (skip i.succ.castSucc) ∧
      bright i.succ ∘ skip i.succ.castSucc = bright i.castSucc ∘ skip i.succ.castSucc := by
  constructor
  · apply DFunLike.ext _ _
    intro z
    apply Fin.ext
    simp only [arrow_apply,twice_val,skip_val,Fin.val_succ,Fin.val_castSucc]
    split_ifs <;> omega
  funext z
  apply propext
  simp only [Function.comp_apply,bright,skip_val,Fin.val_succ,Fin.val_castSucc]
  split_ifs <;> omega

end SharpPeriods.Hyperdescent
