module

public import PeriodMixedFlags.Criterion

@[expose] public section

/-!
# Indexed rational Betti data and their algebraic period modules
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedFlags

open AlgebraicBundle GeometricPeriods HodgeBundles MixedComparison PerversePeriods
open HodgeWeights (Flag Realizes)
variable {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}

structure System (P : Pair S) (l : ℕ) (k : ℕ → ℤ) where
  W : Fin (l+1) → Flag P
  G : ℤ → Flag P
  n : Fin l → ℕ
  a : Fin l → ℤ
  graded : (betti W G a).Polarization n
  rational : RationalHodge.RationalData ⟨betti W G a,graded⟩
  increasing : ∀ j,j+1 < l → k j < k (j+1)
  index : ∀ i,2 * a i + n i = k i.val

variable (T : System P l k) (A : Realization P d)

abbrev Accepted := Conditions T.W T.G A

theorem realizable (h : Accepted T A) : Realizable T.W T.G T.a A T.graded :=
  assembly A T.graded (fun i x => T.rational.rational x i) h

def filtered (h : Accepted T A) := (realizable T A h).choose
def graded (h : Accepted T A) : Polarized A (filtered T A h) := (realizable T A h).choose_spec.choose

theorem realizes (h : Accepted T A) : (filtered T A h).shift = T.a ∧
    data (graded T A h) = ⟨betti T.W T.G T.a,T.graded⟩ :=
  (realizable T A h).choose_spec.choose_spec

def moduleFlags (h : Accepted T A) : PerverseMorphisms.Flags A l k where
  depth := T.n
  steps := bifiltered A (filtered T A h)
  graded := graded T A h
  rational := by rw [(realizes T A h).2]; exact T.rational
  indexed := ⟨T.increasing,fun i => by
    change 2 * (filtered T A h).shift i + T.n i = k i.val
    rw [(realizes T A h).1,T.index]⟩

theorem agreement (h : Accepted T A) : flags (moduleFlags T A h).steps = betti T.W T.G T.a :=
  congrArg Sigma.fst (realizes T A h).2

end SharpPeriods.MixedFlags
