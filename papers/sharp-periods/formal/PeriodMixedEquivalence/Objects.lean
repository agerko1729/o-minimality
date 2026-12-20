module

public import PeriodMixedEquivalence.Composition

@[expose] public section

/-!
# Relative perverse modules and graded-polarized rational variations on one stratum
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedEquivalence

open GeometricPeriods PerversePeriods PerverseMorphisms
open RelativeBetti.Coefficients (higher)
variable {S : Schemes.Space} [Smooth S.hom] {d : ℤ} {l : ℕ} {k : ℕ → ℤ}

structure Bundle (S : Schemes.Space) [Smooth S.hom] (d : ℤ) (l : ℕ) (k : ℕ → ℤ) where
  P : Pair S
  A : Realization P d
  F : Flags A l k

structure Betti (S : Schemes.Space) [Smooth S.hom] (d : ℤ) (l : ℕ) (k : ℕ → ℤ) where
  P : Pair S
  T : MixedFlags.System P l k
  regular : MixedFlags.Accepted T (PerversePeriods.canonical P d)

variable (X Y : Bundle S d l k) (R T : Betti S d l k)

def read : Betti S d l k :=
  ⟨X.P,MixedLanguage.extract X.A X.F,
    (MixedLanguage.equivalent _ X.A _).mp (MixedLanguage.accept X.A X.F)⟩

def realize : Bundle S d l k :=
  ⟨R.P,PerversePeriods.canonical R.P d,MixedFlags.moduleFlags R.T _ R.regular⟩

theorem recovery : read (realize R) = R := by
  cases R with
  | mk P T r =>
    change Betti.mk P (MixedLanguage.extract _ (MixedFlags.moduleFlags T _ r)) _ = _
    congr 1
    exact MixedLanguage.recover T _ r

abbrev DHom := {f : arrow X.A Y.A // OverQ X.A Y.A f ∧ Algebraic f X.F Y.F}
abbrev QHom := {g : higher R.P ⟶ higher T.P // MixedFlags.Compatible R.T T.T g}

theorem allowed (g : higher X.P ⟶ higher Y.P) :
    MixedFlags.Compatible (read X).T (read Y).T g ↔ Preserves g X.F Y.F := Iff.rfl

theorem marked (g : higher R.P ⟶ higher T.P) :
    MixedFlags.Compatible R.T T.T g ↔ Preserves g (realize R).F (realize T).F := by
  have h := allowed (realize R) (realize T) g
  change MixedFlags.Compatible (MixedLanguage.extract _ (MixedFlags.moduleFlags R.T _ R.regular))
    (MixedLanguage.extract _ (MixedFlags.moduleFlags T.T _ T.regular)) g ↔ _ at h
  rw [MixedLanguage.recover,MixedLanguage.recover] at h
  exact h

end SharpPeriods.MixedEquivalence
