module

public import PeriodHodgeFlags.Frame

@[expose] public section

/-!
# Specializing coordinates of algebraic sections
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeFlags

open AlgebraicBundle HodgeBundles HodgeComparison MixedInverseImage
open scoped AffineRings
variable {S : Schemes.Space} {M : S.left.Modules} (H : Fibers M) (C : Chart M)

variable {U : Op S} {x : Schemes.Point S} (k : U ≤ C.U) (hx : x ∈ Op.locus U)

theorem frame_eq (j : Fin C.r) :
    sectionValue (C.basis.frame k j) x = Map.Frame.basis x C.basis (k hx) j := by
  refine Eq.trans ?_ (Map.Frame.basis_eq x C.basis (k hx) j).symm
  exact (congrArg (fun v => sectionValue v x) (C.basis.res le_rfl k j)).symm.trans
    (MixedStalks.restrict_value x k hx _)

theorem specializes (v : Fin C.r → Op.ring U) :
    sectionValue ((C.basis.frame k).equivFun.symm v) x =
      (Map.Frame.basis x C.basis (k hx)).equivFun.symm (MixedStalks.scalar x hx ∘ v) := by
  have hm : Schemes.origin x ∈ U.val := hx
  rw [Module.Basis.equivFun_symm_apply,Module.Basis.equivFun_symm_apply,← MixedStalks.germ M x hm]
  simp only [map_sum,MixedStalks.germ M x hm,MixedStalks.multiple (M := M) x hm,frame_eq C k hx,comp_apply]

theorem coefficients (v : Op.sections U M) (j : Fin C.r) :
    (Map.Frame.basis x C.basis (k hx)).equivFun (sectionValue v x) j =
      MixedStalks.scalar x hx ((C.basis.frame k).equivFun v j) := by
  have h := specializes C k hx ((C.basis.frame k).equivFun v)
  rw [LinearEquiv.symm_apply_apply] at h
  rw [h,LinearEquiv.apply_symm_apply]
  rfl

end SharpPeriods.HodgeFlags
