module

public import PeriodAdmissibleBetti.Disc
public import PeriodAdmissibleBetti.Paths
public import PeriodAdmissibleGraded

@[expose] public section

/-!
# Changing base point, orientation, and winding number
-/

noncomputable section

namespace SharpPeriods.AdmissibleBetti

open Set Function AlgebraicGeometry GeometricPeriods RelativeBetti
open RelativeBetti.Monodromy (forms moveQ scalar rank exponent)
open MixedComparison (V)
open scoped Schemes
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (s : Schemes.Point S)

variable {P s} {l : ℕ} {W : Filtration P l} {c : Fin l → ℤ}
open AdmissibleOperator (monodromy)
open AdmissibleWeights (Chain Passes candidate)
open RelativeMonodromy (Relative)
variable {γ : Path s s}

variable {t : Schemes.Point S} {δ : Path t t}

theorem across (w : Weights W c) (h : Monodromy.Bound P γ) (a : Path s t)
    (u : (γ.trans a).Homotopic (a.trans δ)) :
    (C2 γ W c ↔ C2 δ W c) ∧ ∀ k,(MQ γ W c k).map (moveQ P a).toLinearMap=MQ δ W c k := by
  have r : rank P s=rank P t := (Monodromy.cycles P a).finrank_eq
  have v := (AdmissibleScalars.iso (moveQ P a) (square P a u) (w.transportQ a)).difference (e P s)
  constructor
  · rw [(result w h.conclusion).test,(result w (h.across a u).conclusion).test]
    unfold Test e
    rw [← r]
    exact v.passes c _
  intro k
  unfold MQ e
  rw [← r]
  exact AdmissibleScalars.equivariant (moveQ P a) v.forward.operator (w.transportQ a) c (Fin.last l) k

theorem reverse (h : Monodromy.Bound P γ) : C2 γ.symm W c ↔ C2 γ W c :=
  exists_congr fun _ => AdmissibleOperator.reverse h.rational (opposite P γ)

theorem repeated (h : Monodromy.Bound P γ) {a : Path s s} {m : ℕ} (hm : m≠0)
    (ha : TQ P a=TQ P γ ^ m) : C2 a W c ↔ C2 γ W c := by
  have he := (Monodromy.positive (rank P s)).ne'
  unfold C2 NQ
  rw [ha]
  exact exists_congr fun _ => AdmissibleOperator.ramify he he hm h.rational
    (Monodromy.repeated _ h.rational m)

theorem stationary (w : Weights W c) (h : Monodromy.Bound P γ) (u : TQ P γ ^ e P s=1) :
    C2 γ W c := by
  have p := AdmissibleOperator.chain_diff (w.stalk γ) (e P s)
  exact ⟨_,((result w h.conclusion).q.difference _).mpr
    (AdmissibleGraded.relative p (AdmissibleGraded.simple (sub_eq_zero.mpr u)))⟩


end SharpPeriods.AdmissibleBetti
