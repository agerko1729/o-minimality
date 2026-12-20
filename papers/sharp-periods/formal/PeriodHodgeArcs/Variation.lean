module

public import PeriodHodgeArcs.Subspaces
public import PeriodMixedEquivalence

@[expose] public section

/-!
# A curve criterion for the essential image of mixed comparison
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeArcs

open AlgebraicBundle GeometricPeriods HodgeFlags MixedInverseImage PerversePeriods
open scoped AffineRings
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ} {l : ℕ} {k : ℕ → ℤ}

variable (T : MixedFlags.System P l k) (A : Realization P d)

/-- The boundary test uses holomorphic extension in projective
space along meromorphic arcs of the base. -/
structure Conditions : Prop where
  rising : ∀ i : Fin l,T.W i.castSucc ≤ T.W i.succ
  parallel : ∀ i,Hodge.Parallel P.germs (fun x v => v ∈ T.W i x)
  decreasing : ∀ p,T.G (p+1) ≤ T.G p
  arcs : ∀ p,Test A.image (T.G p)
  griffiths : ∀ p,HodgeFlags.Transverse A.image (T.G (p+1)) (T.G p)

theorem accepted : Conditions T A ↔ MixedFlags.Accepted T A :=
  ⟨fun h => ⟨h.rising,h.parallel,h.decreasing,fun p => (step _ _).mp (h.arcs p),h.griffiths⟩,
    fun h => ⟨h.rising,h.parallel,h.filtered.decreasing,fun p => (step _ _).mpr (h.filtered.step p),
      h.filtered.transverse⟩⟩

theorem mixed (B : Realization P d) : Conditions T A ↔ ∃ Y,MixedLanguage.extract B Y = T :=
  (accepted T A).trans (MixedLanguage.characterization T A B)

def variation (h : Conditions T A) : MixedEquivalence.Betti S d l k :=
  ⟨P,T,(MixedLanguage.equivalent T A _).mp ((accepted T A).mp h)⟩

theorem image (h : Conditions T A) :
    MixedEquivalence.read (MixedEquivalence.realize (variation T A h)) = variation T A h :=
  MixedEquivalence.recovery _

end SharpPeriods.HodgeArcs
