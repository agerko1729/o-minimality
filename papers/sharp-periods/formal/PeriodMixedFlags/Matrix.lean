module

public import PeriodMixedFlags.Rank

@[expose] public section

/-!
# Minors testing independence of local algebraic sections
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedFlags

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison MixedComparison
open HodgeWeights (Flag Realizes fibers)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (W T : Flag P)
  {x : Schemes.Point S} {U V' : S.left.Opens}
variable (C : Chart D.M) {r : ℕ} (v : Fin r → C.sections) (f : Fin r → Fin C.r)

abbrev basis (h : x ∈ Op.locus C.U) := (Map.Frame.basis x C.basis h).map (D.identify.toDR x).symm

def matrix : Matrix (Fin r) (Fin r) C.ring := fun i j => C.frame.equivFun (v i) (f j)

theorem evaluated (h : x ∈ Op.locus C.U) :
    MixedStalks.scalar x h (matrix D C v f).det = HodgeFlags.plucker (basis D C h) (read D x h ∘ v) f := by
  rw [HodgeFlags.plucker,RingHom.map_det]
  congr 1
  ext i j
  rw [HodgeFlags.matrix_eq,comp_apply,value D (U := C.U.val) h (v i)]
  change _ = ((Map.Frame.basis x C.basis h).map (D.identify.toDR x).symm).equivFun
    ((D.identify.toDR x).symm (sectionValue (v i) x)) (f j)
  simp only [Module.Basis.equivFun_apply,Module.Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact (HodgeFlags.coefficients C le_rfl h (v i) (f j)).symm

theorem independent {L : Type} [AddCommGroup L] [Module ℂ L] {n : ℕ}
    (E : Module.Basis (Fin n) ℂ L) (w : Fin r → L) (g : Fin r → Fin n)
    (h : HodgeFlags.plucker E w g ≠ 0) : LinearIndependent ℂ w := by
  let F : L →ₗ[ℂ] Hodge.Vec r := LinearMap.pi fun i => (LinearMap.proj (g i)).comp E.equivFun.toLinearMap
  apply LinearIndependent.of_comp F
  have he : F ∘ w = (HodgeFlags.matrix E w g).transpose.col := by
    ext i j
    exact (HodgeFlags.matrix_eq E w g i j).symm
  rw [he,Matrix.linearIndependent_col_iff_isUnit,Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose]
  exact isUnit_iff_ne_zero.mpr h

end SharpPeriods.MixedFlags
