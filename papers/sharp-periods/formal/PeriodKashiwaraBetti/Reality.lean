module

public import PeriodKashiwaraLimit.Theorem
public import PeriodAdmissibleBetti
public import PeriodDeligneTate

@[expose] public section

/-!
# The monodromy weights and logarithm on the rational perverse stalk
-/

noncomputable section

namespace SharpPeriods.KashiwaraBetti

open Function Set AlgebraicGeometry GeometricPeriods Deligne DeligneGeometry
open RelativeBetti.Monodromy (scalar)
open AdmissibleBetti (NC MC Q Weights Filtration C2)
open MixedComparison (V)
open scoped Schemes Classical
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ}
  {s : Schemes.Point S} {γ : Path s s} {W : AdmissibleBetti.Filtration P l} {c : Fin l → ℤ}



abbrev bar (P : Pair S) (s : Schemes.Point S) := Conjugation.lattice (P.lattice.full s)

theorem rational_log (P : Pair S) (γ : Path s s) :
    MapsTo (NC P γ) (P.lattice.carrier s) (RationalHodge.fractions (P.lattice.carrier s)) := by
  rw [← AdmissibleBetti.fractions]
  intro x hx
  have e : x∈range (scalar P s) := by rw [AdmissibleBetti.fractions];exact RationalHodge.integral _ hx
  obtain ⟨y,rfl⟩ := e
  exact ⟨_,(AdmissibleBetti.compare P γ y).symm⟩

theorem real_log (P : Pair S) (γ : Path s s) : (bar P s).Real (bar P s) (NC P γ) :=
  fun v => (RationalHodge.natural (P.lattice.full s) (P.lattice.full s) _ (rational_log P γ) v).symm

theorem rational_limit (h : AdmissibleBetti.Result γ W c) (k : ℤ) :
    RationalHodge.Rational (P.lattice.carrier s) (MC γ W c k) := by
  rw [RationalHodge.rational_iff,← AdmissibleBetti.fractions,h.extendsQ]
  exact DeligneTate.generated (image_subset_range _ _)

variable (F : ℤ → Submodule ℂ (V P s)) (t : Antitone F)

theorem horizontal (h : KashiwaraLimit.Shift (NC P γ) F 1) :
    KashiwaraLimit.Horizontal ((bar P s).flags F t) (NC P γ) := by
  intro b
  cases b
  · exact h
  intro k v hv
  change (bar P s).bar (NC P γ v)∈F (k-1)
  rw [← real_log P γ v]
  exact h k hv


end SharpPeriods.KashiwaraBetti
