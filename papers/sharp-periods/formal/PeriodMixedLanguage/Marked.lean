module

public import PeriodMixedLanguage.Intermediate
public import PeriodMixedLanguage.Recover

@[expose] public section

/-!
# Selecting prescribed systems without postulating a mixed structure on every pair
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedLanguage

open AlgebraicBundle GeometricPeriods GeometricScalar PerversePeriods SharpLN.LN SharpLN.Filtration Converse
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {j : ℕ}

/-- Any condition on the specified indexed rational flags, forms and
polarizations. The condition can hold nowhere for a given pair. -/
abbrev Mark := ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (_d : ℕ) {l : ℕ} {k : ℕ → ℤ},
  MixedFlags.System P l k → Prop

variable (R : Mark)

def betti : Selection := fun {S _ P} D => ∃ d : ℕ,GeometricLanguage.Stratum S d ∧
  (PerversePeriods.canonical P d).image = D ∧
  ∃ (l : ℕ) (k : ℕ → ℤ) (T : MixedFlags.System P l k),R d T ∧ MixedFlags.Accepted T (PerversePeriods.canonical P d)

def algebraic : Selection := fun {S _ P} D => ∃ d : ℕ,GeometricLanguage.Stratum S d ∧
  ∃ (A : Realization P d) (l : ℕ) (k : ℕ → ℤ) (Y : PerverseMorphisms.Flags A l k),
    A.image = D ∧ R d (extract A Y)

theorem sharp_input {D : Image P} (h : algebraic R D) : PerversePeriods.all D := by
  obtain ⟨d,s,A,_,_,_,e,_⟩ := h
  exact ⟨s.1,d,s.2,A,e⟩

theorem convert {D : Image P} (h : betti R D) : algebraic R D := by
  obtain ⟨d,s,e,l,k,T,u,v⟩ := h
  let A := PerversePeriods.canonical P d
  exact ⟨d,s,A,l,k,MixedFlags.moduleFlags T A v,e,by rw [recover]; exact u⟩

theorem canonical {D : Image P} (h : algebraic R D) :
    ∃ E : Image P,betti R E ∧ GeometricComparison.regular E ∧ GeometricComparison.regular D := by
  obtain ⟨d,s,A,l,k,Y,rfl,u⟩ := h
  let B := PerversePeriods.canonical P d
  refine ⟨B.image,⟨d,s,rfl,l,k,extract A Y,u,(equivalent _ A B).mp (accept A Y)⟩,?_,?_⟩
  · exact GeometricLanguage.constructed.regular ⟨d,s,rfl⟩
  · exact A.regular

end SharpPeriods.MixedLanguage
