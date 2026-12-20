module

public import PeriodBoundaryGenericSystem.Model

@[expose] public section

/-!
# A geometric generic test with no choice of rational coordinates or filtration inputs
-/

namespace SharpPeriods.BoundaryGenericSystem

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Descent to an accepted realization from a single dominant generically rational comparison
-/

section d85dense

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

variable {B:Schemes.Space}[Smooth B.hom]{P:Pair B}{n:ℕ}{a:C(Point B,Point S)}
    (L:Link p i n P a){l:ℕ}{w:ℕ→ℤ}(V:System P l w)
    {d:ℤ}{D:PerversePeriods.Realization P d}(t:Accepted V D)
variable (f:affine A⟶B)

omit [Algebra.FiniteType ℂ A] in
theorem dense_principal (s:A)(h:s≠0):DenseRange (principal s).left:=by
  unfold DenseRange
  rw [Schemes.principal_range]
  change Dense (PrimeSpectrum.basicOpen s:Set (PrimeSpectrum A))
  exact (PrimeSpectrum.basicOpen s).isOpen.dense ⟨⟨⊥,inferInstance⟩,h⟩

include t in
theorem dominant (hf:DenseRange f.left)(e:points g=a.comp (points f))(h:Geometric A M.R M.I)
    (r:A)(hr:r≠0)(v:∀x:Pt A,MarkedScheme.atPt x r≠0→L.Records (steps p i n false) (steps p i n true) V (along f x)):
    Both V D:=by
  obtain ⟨q,hq,t'⟩:=of_model p i g M h
  let s:=q*r
  have hs:s≠0:=mul_ne_zero hq hr
  obtain ⟨w',_,z,j⟩:=t' s (dvd_mul_right ..) hs
  let u:=principal s≫f
  let b:=principal s≫g
  obtain ⟨_,_,U,j',l'⟩:=(j n).1
  let K:=chart p i n b z
  let E:=PerversePeriods.canonical (pair p i n b z) 0
  have eqn:points b=a.comp (points u):=by
    rw [show points b=_ from BoundaryRestriction.comp g (principal s),e,
      show points u=_ from BoundaryRestriction.comp f (principal s),ContinuousMap.comp_assoc]
  have y (zz:Pt (Localization.Away s)):L.Records (steps p i n false) (steps p i n true) V (along u zz):=by
    rw [show along u=_ from Schemes.along_comp (principal s) f,comp_apply]
    exact v _ (BoundaryPointSpread.nonzero (dvd_mul_left r q) zz)
  have a':DenseRange u.left:=hf.comp (dense_principal s hs) f.left.continuous
  have :LocallyOfFiniteType (u.left≫B.hom):=by rw [u.w];infer_instance
  have :LocallyOfFiniteType u.left:=locallyOfFiniteType_of_comp _ B.hom
  have:=LocallyOfFiniteType.isLocallyNoetherian B.hom
  have:=Algebra.FiniteType.isNoetherianRing ℂ (Localization.Away s)
  have :TopologicalSpace.NoetherianSpace (affine (Localization.Away s)).left:=inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum (Localization.Away s)))
  have :LocallyOfFinitePresentation u.left:=by infer_instance
  have :QuasiCompact u.left:=by infer_instance
  have m:=L.covers K _ _ eqn y (fun zz=>(j' zz).2) t (l' _ E).1 (l' _ E).2
  exact BoundaryRestriction.dense t isOpen_interior (BoundaryDense.dense_cover u a') (fun _ hx=>m _ (interior_subset hx))

end d85dense

/-!
## A geometric generic test with no choice of rational coordinates or filtration inputs
-/

section d85cert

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

variable {B:Schemes.Space}[Smooth B.hom]{P:Pair B}{n:ℕ}{a:C(Point B,Point S)}
    (L:Link p i n P a){l:ℕ}{w:ℕ→ℤ}(V:System P l w)
    {d:ℤ}{D:PerversePeriods.Realization P d}(t:Accepted V D)
variable (f:affine A⟶B)

def Recognition:Prop:=∀{B:Schemes.Space}[Smooth B.hom]{P:Pair B}{n:ℕ}{a:C(Point B,Point S)}
    (L:Link p i n P a){l:ℕ}{w:ℕ→ℤ}(V:System P l w)
    {d:ℤ}{D:PerversePeriods.Realization P d},Accepted V D → ∀(f:affine A⟶B),
    DenseRange f.left → points g=a.comp (points f) → Geometric A M.R M.I →
    ∀r:A,r≠0 → (∀x:Pt A,MarkedScheme.atPt x r≠0→L.Records (steps p i n false) (steps p i n true) V (along f x)) →
    Both V D

theorem recognition:Recognition p i g M:=by
  intro B _ P n a L l w V d D t f
  exact dominant p i g M L V t f

def Claims:Prop:=∀{S X Y:Schemes.Space}(p:X⟶S)(i:Y⟶X)
    [LocallyOfFiniteType S.hom][LocallyOfFiniteType X.hom][CompactSpace X.left]
    [IsAffineHom p.left][IsClosedImmersion i.left]
    {A:Type}[CommRing A][Algebra ℂ A][Algebra.FiniteType ℂ A][IsDomain A]
    (g:affine A⟶S),Nonempty (Model p i g) ∧ ∀M:Model p i g,
    (Test p i g ↔ Geometric A M.R M.I) ∧ (Full p g ↔ Whole A M.R) ∧
    (Geometric A M.R M.I ↔ Result p i g) ∧ (Whole A M.R → Result p i g) ∧ Recognition p i g M

theorem verified:Claims:=by
  intro S X Y p i _ _ _ _ _ A _ _ _ _ g
  exact ⟨model p i g,fun M=>⟨test p i g M,full p i g M,iff_result p i g M,complete p i g M,recognition p i g M⟩⟩

end d85cert

end
end SharpPeriods.BoundaryGenericSystem
