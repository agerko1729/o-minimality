module

public import PeriodHodgeWeights.System

@[expose] public section

/-!
# Rational parallel Betti flags algebraize uniquely in every geometric realization
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open GeometricPeriods HodgeBundles PerversePeriods

structure Claims : Prop where
  subspace : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ}
    (A : Realization P d) (W : Flag P), Rational W →
      (Hodge.Parallel P.germs (fun x v => v ∈ W x) ↔
        ∃ Y : Part A.M,Realizes A.image W Y ∧ HodgeBundles.Preserves A.L Y)
  sections : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S}
    (D : Image P) (W : Flag P) {Y : Part D.M},Realizes D W Y →
      ∀ U : S.left.Opens,(Map.app Y.i U).range = (fibers D W).sections U
  order : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S}
    (D : Image P) (W : Flag P) {Z : Flag P} {A B : Part D.M},
    Realizes D W A → Realizes D Z B → (A ≤ B ↔ W ≤ Z)
  morphism : ∀ {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {d : ℤ}
    (A : Realization P d) (B : Realization Q d) (W : Flag P) (T : Flag Q)
    (hw : RationalFlat W) (ht : RationalFlat T) (f : PerverseMorphisms.arrow A B),
    PerverseMorphisms.Into A B f (weight W A hw) (weight T B ht) ↔
      ∀ x,MapsTo (PerverseMorphisms.onBetti A B f x) (W x) (T x)
  weights : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ}
    (A : Realization P d) {l : ℕ} {depth : Fin l → ℕ} (z : MixedComparison.Data P depth),
    (∀ i,Rational (fun x => z.1.W x i)) → (RationalHodge.Weights z ↔ ∃ Y,Algebraic A z Y)
  grades : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ}
    (A : Realization P d) {l : ℕ} {depth : Fin l → ℕ} (z : MixedComparison.Data P depth),
    RationalHodge.Weights z → RationalHodge.RationalData z →
      (∃ Y,Algebraic A z Y) ∧ ∀ x i,Hodge.Full (RationalHodge.Z z x i)

theorem verified : Claims := ⟨@correspondence,@sections,@inclusions,@natural,@system,@graded⟩

end SharpPeriods.HodgeWeights
