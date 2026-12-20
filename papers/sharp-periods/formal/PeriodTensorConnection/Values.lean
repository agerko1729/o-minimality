module

public import PeriodTensorConnection.Equivalent
public import PeriodTensorConnection.Dual
public import PeriodFreeConnection.Partial
public import PeriodFreeConnection.Dual

@[expose] public section

/-!
# Agreement of all horizontal readings on the localized lattice
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection

open FreeConnection

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B]
  {r : ℕ} {F : FormalConnection.Flat B (Fin r → B)} {q : A}
  (E : ApparentLattice.Extension F q) [IsLocalization.Away q B]

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped Topology AlgebraicGeometry Schemes
variable {n k : ℕ} (C : Coframe.Coordinates ℂ A (Fin n)) (D : Coframe.Coordinates ℂ B (Fin k))
  (S : Split A E.lattice) [Smooth (space A).hom] [SheafOfModules.IsLocallyFree S.sh]

abbrev base (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B] :=
  Schemes.along (Schemes.specMap (IsScalarTower.toAlgHom ℂ A B))

omit [Algebra.FormallyEtale A B] [Smooth (space A).hom] in
theorem base_read (x : Schemes.Point (space B)) (a : A) :
    read x (algebraMap A B a) = read (base A B x) a := by
  have h : (read x).comp (IsScalarTower.toAlgHom ℂ A B) = read (base A B x) := by
    apply Schemes.spec_inj
    rw [Schemes.spec_comp,FreeConnection.read,FreeConnection.read,Schemes.spec_recover,Schemes.spec_recover]
    rfl
  exact DFunLike.congr_fun h a

variable (x : FieldPoint (space B) ℂ)

theorem complex_fiber :
    ∃ v : (FieldPoint.space (base A B x) S.sh) ≃ₗ[ℂ] (x.space (sheaf B r)),
      ∀ w, v (S.point (base A B x) w) = copy (read x) (fieldFrame x r) w.val := by
  obtain ⟨v,hv⟩ := equiv E (read x) _ (base_read x) S (S.fiber (base A B x))
  refine ⟨v.trans (coordinates x r).symm, fun w => ?_⟩
  rw [LinearEquiv.trans_apply,← S.fiber_map,hv]
  apply (coordinates x r).injective
  rw [LinearEquiv.apply_symm_apply]
  change copy _ _ w.val = (coordinates x r) (copy _ _ w.val)
  simp only [copy,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg _ ((fieldFrame x r).equiv_apply i (standard ℂ r) (.refl _)).symm

def readings : Dual S.sh (base A B x) ≃ₗ[ℂ] Dual (sheaf B r) x :=
  ((dualFiber S.sh (base A B x)).symm.trans (complex_fiber E S x).choose.symm.dualMap).trans
    (dualFiber (sheaf B r) x)

theorem reading (b : Dual S.sh (base A B x)) (U : Op (space B)) (h : x ∈ Op.locus U)
    (V : Op (space A)) (h' : base A B x ∈ Op.locus V) (w : E.lattice) :
    (readings E S x b).eval (FreeConnection.lift U w.val) = b.eval (S.assign V w) := by
  let v := (complex_fiber E S x).choose
  obtain ⟨z,rfl⟩ := (dualFiber S.sh (base A B x)).surjective b
  simp only [readings,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  change x.center ∈ U.val at h
  change FieldPoint.center (base A B x) ∈ V.val at h'
  rw [dual_eval _ _ _ U h,dual_eval _ _ _ V h',S.push_eq (base A B x) V h' w,push_lift x U h w.val]
  change z (v.symm (copy (read x) (fieldFrame x r) w.val)) = z (S.point (base A B x) w)
  have hv := (complex_fiber E S x).choose_spec w
  rw [← hv,LinearEquiv.symm_apply_apply]

end SharpPeriods.TensorConnection
