module

public import PeriodHodgeWeights.Operators
public import PeriodPerverseMorphisms.Subbundles

@[expose] public section

/-!
# The correspondence between rational flat subspaces and algebraic subbundles
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison PerversePeriods
variable {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {d : ℤ}
  (A : Realization P d) (B : Realization Q d) (W : Flag P)

abbrev Rational (W : Flag P) := ∀ x,RationalHodge.Rational (RationalHodge.fractions (P.lattice.carrier x)) (W x)

theorem correspondence (h : Rational W) :
    Hodge.Parallel P.germs (fun x v => v ∈ W x) ↔
      ∃ Y : Part A.M,Realizes A.image W Y ∧ HodgeBundles.Preserves A.L Y := by
  constructor
  · intro he
    let hw : RationalFlat W := ⟨fun x => (RationalHodge.rational_iff _ _).mpr (h x),he⟩
    exact ⟨weight W A hw,weight_eq W A hw,preserves W A hw⟩
  rintro ⟨Y,he,hy⟩
  have hp := Map.parallel (HodgeBundles.Preserves.stable _ hy) A.image.identify
  have hw : Y.space A.image.identify = W := funext he
  rwa [← hw]

theorem same {Y Z : Part A.M} (hy : Realizes A.image W Y) (hz : Realizes A.image W Z) (U : S.left.Opens) :
    (Map.app Y.i U).range = (Map.app Z.i U).range :=
  (sections _ _ hy U).trans (sections _ _ hz U).symm

theorem natural (T : Flag Q) (hw : RationalFlat W) (ht : RationalFlat T) (f : PerverseMorphisms.arrow A B) :
    PerverseMorphisms.Into A B f (weight W A hw) (weight T B ht) ↔
      ∀ x, MapsTo (PerverseMorphisms.onBetti A B f x) (W x) (T x) := by
  refine (PerverseMorphisms.into_iff A B f _ _).trans ?_
  exact forall_congr' fun x => by rw [weight_eq W A hw x,weight_eq T B ht x]

end SharpPeriods.HodgeWeights
