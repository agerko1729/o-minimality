module

public import PeriodRelativeBettiNerve.Restrict
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# The augmented Čech nerve of a relation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set CategoryTheory

theorem omissions {n : ℕ} (i j : Fin (n+1)) (h : i ≤ j) (z : Fin n) :
    j.succ.succAbove (i.succAbove z) = i.castSucc.succAbove (j.succAbove z) := by
  simp only [Fin.succAbove]
  split_ifs <;> apply Fin.ext <;> simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at * <;> omega

variable {X Y : TopCat.{0}} (R : Y → X → Prop)

/-- Including the base point makes level zero the augmentation. -/
abbrev Tuple (n : ℕ) := {z : Y × (Fin n → X) // ∀ i, R z.1 (z.2 i)}

namespace Tuple

variable {n m : ℕ}

def act (u : Fin m → Fin n) : C(Tuple R n,Tuple R m) :=
  ⟨fun x => ⟨(x.1.1,x.1.2 ∘ u),fun i => x.2 (u i)⟩,
    by fun_prop⟩

def base (n : ℕ) : C(Tuple R n,Y) := ⟨fun x => x.1.1,continuous_subtype_val.fst⟩

theorem law (i j : Fin (n+1)) (h : i ≤ j) (x : Tuple R (n+2)) :
    act R i.succAbove (act R j.succ.succAbove x) = act R j.succAbove (act R i.castSucc.succAbove x) :=
  Subtype.ext (Prod.ext rfl (funext fun z => congrArg x.1.2 (omissions i j h z)))

def empty : Tuple R 0 ≃ₜ Y where
  toFun := base R 0
  invFun y := ⟨(y,Fin.elim0),fun i => Fin.elim0 i⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
  right_inv _ := rfl
  continuous_toFun := (base R _).continuous
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

end Tuple

abbrev nerve : Object where
  X i := TopCat.of (Tuple R i)
  face _ j := Tuple.act R j.succAbove
  law _ := Tuple.law R

abbrev projection : Over (nerve R) Y := ⟨Tuple.base R,fun _ _ _ => rfl⟩

variable (U : Set Y)

abbrev pre : (TopCat.of U) → X → Prop := fun y x => R y.val x

def regroup (n : ℕ) : Tuple (pre R U) n ≃ₜ ((projection R).res U).X n where
  toFun z := ⟨⟨(z.1.1.1,z.1.2),z.2⟩,z.1.1.2⟩
  invFun z := ⟨(⟨z.1.1.1,z.2⟩,z.1.1.2),z.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (((continuous_subtype_val.comp continuous_subtype_val.fst).prodMk
    continuous_subtype_val.snd).subtype_mk _).subtype_mk _
  continuous_invFun := (((continuous_subtype_val.fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_subtype_val.snd.comp continuous_subtype_val)).subtype_mk _

theorem restricted : (nerve (pre R U)).Exact ↔ (projection R).exactOn U :=
  (Object.move (regroup R U) (fun _ _ _ => rfl)).trans ((projection R).res_iff U)

end SharpPeriods.Hyperdescent
