module

public import PeriodMixedFlags.Basis

@[expose] public section

/-!
# A retraction onto independent local generators
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedFlags

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison MixedComparison
open HodgeWeights (Flag Realizes fibers)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (W T : Flag P)
  {x : Schemes.Point S} {U V' : S.left.Opens}
namespace Columns
variable {D W} {C : Chart D.M} (B : Columns D W C)

abbrev ring := Op.ring B.O
def select : Op.sections B.O D.M →ₗ[B.ring] (Fin B.size → B.ring) :=
  LinearMap.pi fun i => (LinearMap.proj (B.pivot i)).comp (C.basis.frame B.k).equivFun.toLinearMap

def block := ((SpecializationSheaf.loc C.U B.A.det).toRingHom.mapMatrix B.A).transpose

theorem unit : IsUnit B.block.det := by
  rw [block,Matrix.det_transpose,← RingHom.map_det]
  exact SpecializationSheaf.unit ..

theorem column (i : Fin B.size) : B.select (B.vec i) = B.block.col i := by
  funext j
  exact congrFun (MixedInverseImage.Basis.coeff_cut C.basis le_rfl B.k (B.gen i)) (B.pivot j)

def back := B.block⁻¹.mulVecLin.comp B.select

theorem recover (i : Fin B.size) : B.back (B.vec i) = Pi.single i 1 := by
  change B.block⁻¹.mulVec (B.select (B.vec i)) = _
  rw [B.column,← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ B.unit,Matrix.one_mulVec]

end Columns

end SharpPeriods.MixedFlags
