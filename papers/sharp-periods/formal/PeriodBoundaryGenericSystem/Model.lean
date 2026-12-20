module

public import PeriodBoundaryRationalOpen.Theorem

@[expose] public section

/-!
# Construction of the variations from the geometric generic fiber alone
-/

namespace SharpPeriods.BoundaryGenericSystem

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## The geometric generic criterion for a relative affine curve
-/

section d85test

open scoped Classical Schemes TensorProduct AffineRings AlgebraicGeometry
open Schemes (Point along affine cut specMap principal)
open DeligneRationalCurves (Points locus)
open MarkedScheme (atPt Pt)
open BoundarySpreading (injects large unit)
open BoundarySupport (Off support mark retained)
open BoundaryPointBranches (Good Ordinary)
open BoundaryGeneric (FieldOf)
open BoundaryAffine (T site map)
open BoundaryAffine.Fiber (Q quot)
attribute [local instance] BoundaryDeleting.finite_tensor DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable (A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
    [Algebra A R][IsScalarTower ℂ A R] (I:Ideal R)
    [Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ A][IsDomain A]
local notation "ℰ" => FieldOf A
open BoundaryCurveSystem (Qualifies)
open BoundaryDimension (Bound On iff_open)
open BoundaryRationalOpen (Holds)

/-- The geometric generic fiber is at most one-dimensional. Each of its
irreducible components meeting the complement is a rational curve or a point. -/
def Geometric:Prop:=Bound (T A R ℰ) 1 ∧ Good ℰ (mark A R ℰ I)
def Whole:Prop:=Good ℰ (⊤:Ideal (T A R ℰ))
abbrev Pass (s:A):=∀z:Pt (Localization.Away s),Qualifies R I (along (principal s) z)

theorem opens (v:Geometric A R I):∃r:A,r≠0 ∧ ∀s,r∣s → s≠0 → Pass A R I s:=by
  obtain ⟨a,ha,u⟩:=BoundaryDimension.opens R v.1
  obtain ⟨b,hb,t⟩:=BoundaryRationalOpen.holds A R I v.2
  exact ⟨a*b,mul_ne_zero ha hb,fun s hs ht z=>⟨u s ((dvd_mul_right ..).trans hs) ht z,
    t s ((dvd_mul_left ..).trans hs) ht z⟩⟩

theorem criterion:Geometric A R I ↔ ∃r:A,r≠0 ∧ Pass A R I r:=by
  constructor
  · intro h
    obtain ⟨r,hr,t⟩:=opens A R I h
    exact ⟨r,hr,t r dvd_rfl hr⟩
  rintro ⟨r,hr,h⟩
  exact ⟨(iff_open R _).mpr ⟨r,hr,fun x=>(h x).1⟩,BoundaryRationalOpen.generic A R I r hr fun x=>(h x).2⟩

theorem whole:Whole A R ↔ ∃r:A,r≠0 ∧ ∀x:Pt (Localization.Away r),Ordinary (⊤:Ideal (Q R (along (principal r) x))):=by
  have v:BoundaryRationalOpen.Generic A R ⊤ ↔ Whole A R:=by
    unfold BoundaryRationalOpen.Generic Whole mark
    rw [Ideal.map_top]
  have u (x:Pt A):BoundaryPointBranches.At A R ⊤ x ↔ Ordinary (⊤:Ideal (Q R x)):=by
    unfold BoundaryPointBranches.At
    rw [Ideal.map_top,BoundaryPointBranches.ordinary]
  rw [←v,BoundaryRationalOpen.criterion]
  simp only [Holds,u]

theorem every (h:Whole A R):Geometric A R I:=by
  obtain ⟨r,hr,t⟩:=(whole A R).mp h
  exact (criterion A R I).mpr ⟨r,hr,fun z=>BoundaryCurveSystem.ordinary R I _ (t z)⟩

end d85test

/-!
## Independence of the choice of model for the geometric generic fiber
-/

section d85on

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point along affine cut specMap inclusion fiber fiberMap origin principal)
open BoundaryAffine (map)
open BoundaryChartModel (At Rational Model model qualifies)
open BoundaryCurveSystem (Realizes Agrees Qualifies steps)
open BoundaryRestriction (Link Field Stable Fiber pair chart Served)
open BoundaryDegrees (Trivial)
open RelativeBetti.Geometric (Piece Selectable Supports Partition)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open GeometricStrata (Site)
open MarkedScheme (Pt)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {S X Y:Schemes.Space} (p:X⟶S)(i:Y⟶X)
  [LocallyOfFiniteType S.hom][LocallyOfFiniteType X.hom][CompactSpace X.left]
  [IsAffineHom p.left][IsClosedImmersion i.left]

open BoundaryGeometricSystem (Conclusion Shrinks Every Family)
variable {A:Type}[CommRing A][Algebra ℂ A][Algebra.FiniteType ℂ A][IsDomain A]
    (g:affine A⟶S)(M:Model p i g)

def Good (s:A):=∀z:Pt (Localization.Away s),At p i (along (principal s≫g) z)
def Test:Prop:=∃r:A,r≠0 ∧ Good p i g r
def Full:Prop:=∃r:A,r≠0 ∧ ∀z:Pt (Localization.Away r),Rational (fiber p (along (principal r≫g) z)) ∅
def Result:Prop:=∃r:A,r≠0 ∧ ∀s,r∣s → s≠0→∃(_:Smooth (affine (Localization.Away s)).hom),
  Good p i g s ∧ Conclusion p i (principal s≫g)

omit [LocallyOfFiniteType X.hom][CompactSpace X.left][IsAffineHom p.left][IsClosedImmersion i.left][IsDomain A] in
theorem good (s:A):Good p i g s ↔ Pass A M.R M.I s:=by
  unfold Good Pass
  refine forall_congr' fun z=>?_
  rw [Schemes.along_comp,comp_apply]
  exact BoundaryChartModel.iff_model p i g M _

omit [LocallyOfFiniteType X.hom][CompactSpace X.left][IsAffineHom p.left][IsClosedImmersion i.left] in
theorem test:Test p i g ↔ Geometric A M.R M.I:=by
  rw [criterion]
  simp only [Test,good p i g M]

omit [LocallyOfFiniteType S.hom][LocallyOfFiniteType X.hom][CompactSpace X.left][IsAffineHom p.left][IsClosedImmersion i.left] in
theorem full:Full p g ↔ Whole A M.R:=by
  rw [whole]
  refine exists_congr fun r=>and_congr_right fun _=>forall_congr' fun z=>?_
  rw [Schemes.along_comp,comp_apply]
  exact BoundaryChartModel.whole_iff p i g M _

end d85on

/-!
## Construction of the variations from the geometric generic fiber alone
-/

section d85finish

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point along affine cut specMap inclusion fiber fiberMap origin principal)
open BoundaryAffine (map)
open BoundaryChartModel (At Rational Model model qualifies)
open BoundaryCurveSystem (Realizes Agrees Qualifies steps)
open BoundaryRestriction (Link Field Stable Fiber pair chart Served)
open BoundaryDegrees (Trivial)
open RelativeBetti.Geometric (Piece Selectable Supports Partition)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open GeometricStrata (Site)
open MarkedScheme (Pt)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {S X Y:Schemes.Space} (p:X⟶S)(i:Y⟶X)
  [LocallyOfFiniteType S.hom][LocallyOfFiniteType X.hom][CompactSpace X.left]
  [IsAffineHom p.left][IsClosedImmersion i.left]

open BoundaryGeometricSystem (Conclusion Shrinks Every Family)
variable {A:Type}[CommRing A][Algebra ℂ A][Algebra.FiniteType ℂ A][IsDomain A]
    (g:affine A⟶S)(M:Model p i g)

theorem of_model (h:Geometric A M.R M.I):Result p i g:=by
  have b:map A A=𝟙 _:=by
    change specMap _=𝟙 _
    rw [show BoundaryAffine.inc A A=AlgHom.id ℂ A from rfl,Schemes.spec_id]
  obtain ⟨q,hq,w⟩:=BoundaryPointSpread.openAt A M.R M.I A h.2
  obtain ⟨r,hr,e⟩:=BoundaryPointSpread.choose (BoundaryOff.image g.left.continuous (RelativeBetti.Geometric.selectable p i))
  obtain ⟨v,hv,z⟩:=opens A M.R M.I h
  refine ⟨(q*r)*v,mul_ne_zero (mul_ne_zero hq hr) hv,fun s ha hn=>?_⟩
  have hs:q*r∣s:=(dvd_mul_right ..).trans ha
  have a:=z s ((dvd_mul_left ..).trans ha) hn
  obtain ⟨t,ht⟩:=w s ((dvd_mul_right ..).trans hs) hn
  rw [b,Category.comp_id] at ht
  have u:Supports p i (range (principal s≫g).left):=by
    rw [RelativeBetti.Geometric.range_comp_left]
    exact e s ((dvd_mul_left ..).trans hs)
  have l:Stable p i (principal s≫g):=RelativeBetti.Local.stable _ _ (u.restricted _ _ _ Subset.rfl)
  refine ⟨t,(good p i g M s).mpr a,?_⟩
  exact BoundaryGeometricSystem.apply p i g M _ l (BoundaryCurveSystem.conclude _ _ _ (fun x=>(a x).1) ht)


theorem constructs (v:Test p i g):Result p i g:=by
  obtain ⟨N⟩:=model p i g
  exact of_model p i g N ((test p i g N).mp v)

theorem complete (h:Whole A M.R):Result p i g:=of_model p i g M (every _ _ _ h)

theorem iff_result:Geometric A M.R M.I ↔ Result p i g:=by
  refine ⟨of_model p i g M,fun h=>(test p i g M).mp ?_⟩
  obtain ⟨r,hr,t⟩:=h
  obtain ⟨_,z,_⟩:=t r dvd_rfl hr
  exact ⟨r,hr,z⟩

end d85finish

end
end SharpPeriods.BoundaryGenericSystem
