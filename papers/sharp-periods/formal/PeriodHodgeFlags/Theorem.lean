module

public import PeriodHodgeFlags.Transfer

@[expose] public section

/-!
# Algebraization and transversality of Hodge flags on a period stratum
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeFlags

open GeometricPeriods HodgeBundles PerversePeriods
open HodgeWeights (Flag)

structure Claims : Prop where
  frame : ∀ {S : Schemes.Space} {M : S.left.Modules} {H : MixedInverseImage.Fibers M}
    {C : AlgebraicBundle.Chart M} {r : ℕ} (B V : Frame H C r),B.DefinableHolomorphic → V.DefinableHolomorphic
  subbundle : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (W : Flag P),
    Step D W ↔ ∃ Y : Part D.M,HodgeWeights.Realizes D W Y
  griffiths : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)
    (W T : Flag P) (A B : Part D.M),HodgeWeights.Realizes D W A → HodgeWeights.Realizes D T B → W ≤ T →
      (Transverse D W T ↔ A.Lowers B D.F)
  filtered : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ}
    (A : Realization P d) (G : ℤ → Flag P), Variation A G ↔ ∃ Y,Filtered A G Y
  comparison : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ}
    (A B : Realization P d) (W : Flag P),Step A.image W ↔ Step B.image W
  independence : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ}
    (A : Realization P d) (G : ℤ → Flag P) (B : Realization P d), Variation A G ↔ Variation B G

theorem verified : Claims := ⟨@Frame.invariant,@criterion,@griffiths,@variation,@equivalent,@independent⟩

end SharpPeriods.HodgeFlags
