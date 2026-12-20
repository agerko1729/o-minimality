module

public import PeriodHodgeCurves.Subspaces
public import PeriodMixedLanguage

@[expose] public section

/-!
# Mixed comparison with a meromorphic curve test and no definability hypothesis
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeCurves

open AlgebraicBundle GeometricPeriods HodgeFlags MixedInverseImage PerversePeriods
open scoped AffineRings
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ} {l : ℕ} {k : ℕ → ℤ}

variable (T : MixedFlags.System P l k) (A : Realization P d)

structure Conditions : Prop where
  rising : ∀ i : Fin l,T.W i.castSucc ≤ T.W i.succ
  parallel : ∀ i,Hodge.Parallel P.germs (fun x v => v ∈ T.W i x)
  decreasing : ∀ p,T.G (p+1) ≤ T.G p
  boundary : ∀ p,Test A.image (T.G p)
  griffiths : ∀ p,HodgeFlags.Transverse A.image (T.G (p+1)) (T.G p)

theorem accepted : Conditions T A ↔ MixedFlags.Accepted T A :=
  ⟨fun h => ⟨h.rising,h.parallel,h.decreasing,fun p => (step _ _).mp (h.boundary p),h.griffiths⟩,
    fun h => ⟨h.rising,h.parallel,h.filtered.decreasing,fun p => (step _ _).mpr (h.filtered.step p),
      h.filtered.transverse⟩⟩

theorem mixed (B : Realization P d) : Conditions T A ↔ ∃ Y,MixedLanguage.extract B Y = T :=
  (accepted T A).trans (MixedLanguage.characterization T A B)

end SharpPeriods.HodgeCurves
