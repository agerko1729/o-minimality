module

public import PeriodHodgeFlags.Bundle
public import PeriodHodgeFlags.Frames

@[expose] public section

/-!
# An intrinsic criterion for an algebraic Hodge subbundle
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeFlags

open AlgebraicBundle HodgeBundles HodgeComparison MixedInverseImage
open scoped AffineRings
variable {S : Schemes.Space} {M : S.left.Modules} (H : Fibers M) (C : Chart M)
variable (A : Part M) (E : AlgebraicBundle.Frame.Basis A.N C.U.val)

theorem regular_chart : (algebraicFrame C A E).DefinableHolomorphic := by
  let p := fun f => (entries C A E f).det
  constructor
  · intro x
    obtain ⟨u⟩ := RationalMorphism.inverse C x
    refine ⟨⟨u,fun y f => u.g y (p f),fun f => u.analytic _,Eventually.of_forall fun y => ?_⟩⟩
    exact ⟨1,one_ne_zero,by rw [one_smul]; exact funext fun f => algebraic_eq C A E _ f⟩
  intro f g
  have he : HodgeCoordinates.ratio (algebraicFrame C A E).coordinates f g = fun x => x (p f) / x (p g) :=
    funext fun x => by rw [HodgeCoordinates.ratio,algebraic_eq,algebraic_eq]
  rw [he]
  exact fraction _ _ _

variable [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem fields : DefinableHolomorphic (field A) := by
  intro x
  obtain ⟨C,hx,⟨E⟩⟩ := HodgeBundles.Flat.joint M A.N x
  exact ⟨C,E.r,algebraicFrame C A E,hx,regular_chart C A E⟩

open GeometricPeriods
variable {P : Pair S} (D : Image P) (W : HodgeWeights.Flag P)

theorem equals (Y : Part D.M) :
    HodgeWeights.Realizes D W Y ↔ field Y = HodgeWeights.fibers D W := by
  have he (x) : Y.space D.identify x = (field Y x).map (D.identify.toDR x).symm.toLinearMap :=
    LinearMap.range_comp _ _
  constructor
  · intro h
    funext x
    change _ = (W x).comap _
    rw [← h x,he,Submodule.comap_map_eq_of_injective (D.identify.toDR x).symm.injective]
  intro h x
  rw [he,h,HodgeWeights.fibers,Submodule.map_comap_eq_of_surjective (D.identify.toDR x).symm.surjective]

def Step := DefinableHolomorphic (HodgeWeights.fibers D W)

def part (h : Step D W) : Part D.M := (HodgeWeights.fibers D W).part (covered h)

theorem realizes (h : Step D W) : HodgeWeights.Realizes D W (part D W h) := HodgeWeights.space_eq D W _

theorem criterion : Step D W ↔ ∃ Y : Part D.M,HodgeWeights.Realizes D W Y := by
  refine ⟨fun h => ⟨part D W h,realizes D W h⟩,fun ⟨Y,hy⟩ => ?_⟩
  unfold Step
  rw [← (equals D W Y).mp hy]
  exact fields Y

end SharpPeriods.HodgeFlags
