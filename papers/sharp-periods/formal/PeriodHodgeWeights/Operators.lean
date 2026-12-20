module

public import PeriodHodgeWeights.Parallel
public import PeriodFilteredAction.Modules
public import PeriodRelativeBettiRealization.Canonical

@[expose] public section

/-!
# Stability of the constructed subbundle under the full left action
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open AlgebraicBundle GeometricPeriods MixedComparison Hodge
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S}
  (D : Image P) {x y : Schemes.Point S} {r : ℕ}
open HodgeBundles HodgeComparison
variable (W : Flag P)

theorem stable {A : Part D.M} (ha : Realizes D W A) (hw : RationalFlat W) :
    A.Lowers A D.F := by
  intro U d v
  let s := Map.app A.i U.val v
  change (D.F.affine U).apply d s ∈ (Map.app A.i U.val).range
  rw [sections D W ha]
  intro x hx
  obtain ⟨C,hc,hi⟩ := shrink D.M U.val (Schemes.origin x) hx
  have h : C.U ≤ U := hi
  have hm : Stalk.cut D.M hi s ∈ (fibers D W).sections C.U.val := by
    rw [← sections D W ha,show Stalk.cut D.M hi s = _ from Map.cut A.i hi v]
    exact ⟨_,rfl⟩
  have he := directions D W hw C hm (Op.prolong U C.U h d) x hc
  rw [← D.F.res h (Op.related U C.U h d)] at he
  rwa [MixedStalks.restrict_value x hi hc] at he

variable {d : ℤ} (A : PerversePeriods.Realization P d) (hw : RationalFlat W)

def weight := part A.image W hw (Rational.frames _ A.rational)

theorem weight_eq : Realizes A.image W (weight W A hw) := realizes A.image W hw _

theorem preserves : HodgeBundles.Preserves A.L (weight W A hw) :=
  FilteredAction.preserves A.L _ (stable _ W (weight_eq W A hw) hw)

end SharpPeriods.HodgeWeights
