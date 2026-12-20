module

public import PeriodRelativePotential
public import PeriodBoundaryMaps.Base

@[expose] public section

/-!
# Extension of every meromorphic disc into a proper smooth variety
-/

noncomputable section

namespace SharpPeriods.ProperPrimitives

open Set Function Filter CategoryTheory AlgebraicGeometry
open AlgebraicBundleSheet AlgebraicBundleLine Schemes
open PureCup PureDisk Cycles.Chains
open scoped Topology Classical AffineRings Schemes
set_option autoImplicit false
variable {X Y : Space} {R J : Type} [CommRing R] [Algebra ℂ R] [Fintype J]
  (D : Sheet ℂ R J) (a : affine R ⟶ X)
open AlgebraicBundle (Op)
open PureCharts (cm)
open DeligneCech (points)
open PureLocal (pull)
variable (f : Raw (points X) 1)
open RelativeBetti.DiscMonodromy (Germ)
open AlgebraicBundle (Probe FieldPoint)
open CurveTest.DiscGerm (O K)
open BoundaryCrossings (incl)
open scoped CurveTest CurveTest.DiscGerm
variable [Smooth X.hom] [Smooth Y.hom]


open BoundaryCrossings (zeroAt)
open RelativeBetti.DiscMonodromy (enter)
open HodgeComparison (Curve)

omit [Smooth X.hom] in
theorem regular (V : Op X) (A : Germ (Op.ring V)) (p : Op.ring V →ₐ[ℂ] O)
    (e : A.germ=BoundaryCrossings.incl.comp p) :
    ∃ v : ℂ → Point X,Curve v 0 ∧ (fun z => Op.point V (A.point z))=ᶠ[𝓝[≠] 0] v := by
  let u := fun z : ℂ => if z=0 then zeroAt.comp p else A.point z
  have h : A.point=ᶠ[𝓝[≠] 0] u := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (ite_eq_right (show z≠0 from hz)).symm
  refine ⟨Op.point V ∘ u,Op.point_probe V (fun t : Hodge.Vec 1 => u (t 0)) _ ?_,h.fun_comp _⟩
  intro a
  have ha := (A.germ_rep a).eq (CurveTest.DiscGerm.Rep.regular (p a)) (DFunLike.congr_fun e a)
  have r : CurveTest.DiscGerm.eval (p a)=ᶠ[𝓝 0] fun z => u z a := by
    rw [←nhdsNE_sup_pure,Filter.EventuallyEq,Filter.eventually_sup]
    refine ⟨ha.symm.trans (h.fun_comp (fun b => b a)),?_⟩
    change _=u 0 a
    rw [CurveTest.DiscGerm.eval_origin,show u 0=zeroAt.comp p from ite_eq_left rfl]
    rfl
  exact ((CurveTest.DiscGerm.eval_analytic _).congr r).comp (f:=fun t : Hodge.Vec 1 => t 0) (x:=fun _ => 0) ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin 1 => ℂ) 0).analyticAt _)

theorem extension [UniversallyClosed X.hom] (b : Y ⟶ X) (U : Op Y) (A : Germ (Op.ring U)) :
    ∃ v : ℂ → Point X,Curve v 0 ∧ (fun z => along b (Op.point U (A.point z)))=ᶠ[𝓝[≠] 0] v := by
  obtain ⟨g,hg⟩ := BoundaryOverlap.extends_disc (FieldPoint.ofMap U A.germ ≫ b)
  obtain ⟨V,h,_⟩ := Op.neighborhood ⊤ (g.left (IsLocalRing.closedPoint O)) trivial
  have hv : g.left (IsLocalRing.closedPoint O)∈range (enter V).left :=
    (Chart.support_open_eq _ _).superset h
  obtain ⟨p,hp⟩ := BoundaryOverlap.into_open g (enter V) hv
  let _ : Algebra.FiniteType ℂ (Op.ring V) := inferInstanceAs (Algebra.FiniteType ℂ (Op.chart V).ring)
  obtain ⟨B,e⟩ := RelativeBetti.DiscMonodromy.models (BoundaryCrossings.incl.comp p)
  have ht : FieldPoint.ofMap U A.germ ≫ b=FieldPoint.ofMap V B.germ := by
    change _=specMap _ ≫ enter V
    rw [e,spec_comp,Category.assoc,hp,hg]
  obtain ⟨v,w,k⟩ := regular V B p e
  exact ⟨v,w,(BoundaryMaps.corresponds U A V B ht).trans k⟩

end SharpPeriods.ProperPrimitives
