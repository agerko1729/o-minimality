module

public import PeriodAdmissibleBetti.Loop

@[expose] public section

/-!
# Homotopy and concatenation on the actual rational stalk
-/

noncomputable section

namespace SharpPeriods.AdmissibleBetti

open Set Function AlgebraicGeometry GeometricPeriods RelativeBetti
open RelativeBetti.Monodromy (forms moveQ scalar rank exponent)
open MixedComparison (V)
open scoped Schemes
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (s : Schemes.Point S)


variable {s} {t u : Schemes.Point S} (γ : Path s t) (δ : Path t u)

theorem forms_trans : forms P (γ.trans δ)=(forms P γ).trans (forms P δ) := by
  change (Monodromy.cycles P (γ.trans δ)).symm.dualMap=_
  rw [Monodromy.concatenate]
  rfl

theorem concatenate : moveQ P (γ.trans δ)=(moveQ P γ).trans (moveQ P δ) := by
  apply LinearEquiv.ext
  intro v
  apply Monodromy.injective P u
  rw [LinearEquiv.trans_apply,Monodromy.move_value,Monodromy.move_value,Monodromy.move_value,forms_trans]
  rfl

theorem homotopic {x y : Path s t} (h : x.Homotopic y) : moveQ P x=moveQ P y := by
  have k : forms P x=forms P y :=
    congrArg (fun g : P.cycles s ≃ₗ[ℂ] P.cycles t => g.symm.dualMap) (Monodromy.homotopic P h)
  apply LinearEquiv.ext
  intro v
  apply Monodromy.injective P t
  rw [Monodromy.move_value,Monodromy.move_value,k]

theorem constant (x : Schemes.Point S) : moveQ P (.refl x)=LinearEquiv.refl _ _ := by
  apply LinearEquiv.ext
  intro v
  apply Monodromy.injective P x
  rw [Monodromy.move_value]
  change (Monodromy.cycles P (.refl x)).symm.dualMap _ = _
  rw [Monodromy.constant]
  rfl

theorem opposite (p : Path s s) : TQ P p.symm * TQ P p=1 := by
  have h := homotopic P (Path.Homotopic.trans_symm p)
  rw [concatenate,constant] at h
  exact congrArg LinearEquiv.toLinearMap h

theorem square {a : Path s s} {b : Path t t}
    (h : (a.trans γ).Homotopic (γ.trans b)) (v : Q P s) :
    TQ P b (moveQ P γ v) = moveQ P γ (TQ P a v) := by
  have e := homotopic P h
  rw [concatenate,concatenate] at e
  exact DFunLike.congr_fun e.symm v


end SharpPeriods.AdmissibleBetti
