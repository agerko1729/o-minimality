module

public import PeriodGeometricGlue.Connection

@[expose] public section

/-!
# Global arithmeticity of the descended connection
-/

namespace SharpPeriods.GeometricGlue

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods ApparentPeriods

set_option autoImplicit false

noncomputable section

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

open scoped AffineArithmetic
variable {P} (h : Local P)
private theorem flat_eq {A N : Type} [CommRing A] [Algebra ℂ A] [AddCommGroup N] [Module A N]
    {F G : FormalConnection.Flat A N} (e : F.apply = G.apply) : F = G := by
  cases F; cases G; cases e; rfl

namespace Tile
variable (T : Tile P) (V : Region S) (k : V.U.val ≤ T.O)

def window : Chart (sheaf P) :=
  ⟨V.U,T.basis.restrict k,V.n,V.t,V.d,V.hc,(Variation.SmoothBase.smooth_equations V.hc).some⟩

theorem represented : AffineArithmetic.free ((connection h).affine V.U) (T.frame k) = T.system V k := by
  have e : (T.frame k).equivFun = T.coeff k :=
    LinearEquiv.ext fun a => funext fun j => T.frame_repr k a j
  refine flat_eq (LinearMap.ext fun D => AddMonoidHom.ext fun a => ?_)
  change (T.frame k).equivFun (derive h D ((T.frame k).equivFun.symm a)) = _
  rw [e,derived h T V k,T.coeff_diff,LinearEquiv.apply_symm_apply]

theorem recovered : AffineArithmetic.restriction (T.window V k) (connection h) = T.realization V k := by
  change FreeConnection.model V.frame (AffineArithmetic.free ((connection h).affine V.U) (T.frame k)) = _
  rw [T.represented h V k]
end Tile

theorem everywhere (z : S.left) : ArithmeticOpen.Here (connection h) z := by
  obtain ⟨T,hT⟩ := Local.cover P h z
  obtain ⟨V,hv,i⟩ := Region.near hT
  refine ⟨T.window V i,hv,AffineArithmetic.integral _ _ ?_⟩
  rw [T.recovered h V i]
  exact T.global V i

theorem global [SheafOfModules.IsLocallyFree (sheaf P)] [SheafOfModules.IsFiniteType (sheaf P)] :
    WeylKatz.Bundle.Global (connection h) := by
  exact ArithmeticOpen.global _ (fun _ _ _ p _ => everywhere h p.center)

end
end SharpPeriods.GeometricGlue
