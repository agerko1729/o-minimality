module

public import PeriodBoundaryCartesian.Theorem

@[expose] public section

/-!
# A coordinate-free condition on the integral closed subschemes of a relative fiber
-/

namespace SharpPeriods.BoundaryChartModel

open Set Function Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## An affine model of any Cartesian restriction with its exact complex marking
-/

section d81chart

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point along affine cut specMap inclusion fiber fiberMap origin pr₁ pr₂)
open BoundaryAffine (map)
open BoundaryCartesian (Cartesian)
open BoundaryPointBranches (Good Ordinary Small)
open BoundaryCurveSystem (Bound Qualifies)
open DeligneClosedSupports (immersion)
open BoundaryAffine.Fiber (Q quot)
open MarkedScheme (Pt)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {S X Y:Schemes.Space} (p:X⟶S)(i:Y⟶X)
    {A:Type}[CommRing A][Algebra ℂ A]

theorem marking [LocallyOfFiniteType X.hom][IsClosedImmersion i.left](f:affine A⟶X):
    ∃I:Ideal A,range (along (cut I))=along f ⁻¹' range (along i):=by
  obtain ⟨Z,hZ⟩:=immersion i
  let U:Set (PrimeSpectrum A):=f.left ⁻¹' (Z:Set X.left)
  obtain ⟨I,hI⟩:=(PrimeSpectrum.isClosed_iff_zeroLocus_ideal U).mp (Z.isClosed.preimage f.left.continuous)
  refine ⟨I,Set.ext fun z=>?_⟩
  obtain ⟨x,rfl⟩:=(Schemes.affineHomeo A).surjective z
  have h:along f (specMap x)∈range (along i) ↔ origin (specMap x)∈U:=by
    rw [show range (along i)=_ from hZ]
    change origin (along f (specMap x))∈Z ↔ _
    rw [Schemes.origin_along]
    rfl
  change specMap x∈DeligneModification.mark (cut I) ↔ along f (specMap x)∈range (along i)
  rw [DeligneNormalization.cut_iff,h,hI]
  change x∈AffineRings.V I ↔ I≤(show PrimeSpectrum A from origin (specMap x)).asIdeal
  rw [Schemes.character_ideal]
  rfl

variable [Algebra.FiniteType ℂ A] (g:affine A⟶S)
structure Model where
  R:Type
  [ring:CommRing R]
  [alg:Algebra ℂ R]
  [finite:Algebra.FiniteType ℂ R]
  [base:Algebra A R]
  [tower:IsScalarTower ℂ A R]
  I:Ideal R
  C:Cartesian p i (map A R) (cut I) g
attribute [instance] Model.ring Model.alg Model.finite Model.base Model.tower

variable [LocallyOfFiniteType X.hom][IsAffineHom p.left][IsClosedImmersion i.left]

theorem model:Nonempty (Model p i g):=by
  let Z:=Schemes.pull p g
  have :IsAffineHom (pr₂ p g).left:=inferInstanceAs (IsAffineHom (Limits.pullback.snd p.left g.left))
  have :IsAffine Z.left:=isAffine_of_isAffineHom (pr₂ p g).left
  have :LocallyOfFiniteType Z.hom:=inferInstanceAs (LocallyOfFiniteType (Schemes.pull p g).hom)
  let e:=Hyperdescent.Pair.wholeIso Z
  let R:Type:=(Hyperdescent.whole Z).ring
  let a:=Schemes.algebraMapOf (e.hom≫pr₂ p g)
  let _:=a.toRingHom.toAlgebra
  have :IsScalarTower ℂ A R:=IsScalarTower.of_algebraMap_eq fun x=>(a.commutes x).symm
  have b:map A R=e.hom≫pr₂ p g:=Schemes.spec_recover _
  let f:=e.hom≫pr₁ p g
  obtain ⟨I,hI⟩:=marking i f
  have t:IsPullback f.left (map A R).left p.left g.left:=by
    have h:IsPullback e.hom.left (map A R).left (pr₂ p g).left (𝟙 _):=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id,b,Over.comp_left]⟩
    simpa only [Category.id_comp,f,Over.comp_left] using h.paste_horiz (BoundaryDeleting.square p g)
  exact ⟨{R:=R,I:=I,C:=⟨f,t,hI⟩}⟩

end d81chart

/-!
## A coordinate-free condition on the integral closed subschemes of a relative fiber
-/

section d81rat

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point along affine cut specMap inclusion fiber fiberMap origin pr₁ pr₂)
open BoundaryAffine (map)
open BoundaryCartesian (Cartesian)
open BoundaryPointBranches (Good Ordinary Small)
open BoundaryCurveSystem (Bound Qualifies)
open DeligneClosedSupports (immersion)
open BoundaryAffine.Fiber (Q quot)
open MarkedScheme (Pt)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {S X Y:Schemes.Space} (p:X⟶S)(i:Y⟶X)
    {A:Type}[CommRing A][Algebra ℂ A]

/-- Integral closed subcurves meeting the unmarked locus have genus zero,
and integral isolated points are allowed. -/
def Rational (Z:Schemes.Space)(V:Set (Point Z)):Prop:=
  ∀(R:Type)[CommRing R][Algebra ℂ R][IsDomain R][Algebra.FiniteType ℂ R]
    (f:affine R⟶Z)[IsClosedImmersion f.left], (¬range (along f)⊆V) → Small ℂ R

abbrev At (x:Point S):=Bound p x ∧ Rational (fiber p x) (range (along (fiberMap p x i)))

theorem Rational.pull {V:Set (Point X)}(h:Rational X V)
    (e:S⟶X)[IsClosedImmersion e.left](U:Set (Point S))(v:along e ⁻¹' V⊆U):Rational S U:=by
  intro R _ _ _ _ f _ t
  have :IsClosedImmersion (f≫e).left:=by rw [Over.comp_left];infer_instance
  apply h R (f≫e)
  intro r
  apply t
  rintro _ ⟨y,rfl⟩
  exact v (r ⟨y,congrFun (Schemes.along_comp f e) y⟩)

theorem Rational.mono {U V:Set (Point X)}(h:Rational X U)(t:U⊆V):Rational X V:=
  fun R _ _ _ _ f _ v=>h R f (fun s=>v (s.trans t))

theorem off {R:Type}[CommRing R][Algebra ℂ R][Algebra.FiniteType ℂ R](I J:Ideal R)(h:J.IsPrime)
    (v:¬I≤J):¬range (along (cut J))⊆range (along (cut I)):=by
  intro t
  apply v
  intro a ha
  refine AlgebraicBundleExtension.detects J h.isRadical (fun x hx=>?_ )
  have b:specMap x∈range (along (cut J)):=(DeligneNormalization.cut_iff J x).mpr hx
  exact (DeligneNormalization.cut_iff I x).mp (t b) ha

theorem detect [Algebra.FiniteType ℂ A](I:Ideal A)(t:Rational (affine A) (range (along (cut I)))):
    Good ℂ I:=by
  intro J hJ u
  have:=hJ.isPrime
  exact t _ (cut J) (off I J hJ.isPrime u)

variable [Algebra.FiniteType ℂ A][LocallyOfFiniteType S.hom] (g:affine A⟶S)
    (M:Model p i g)(x:Pt A)
local notation "K" => Q M.R x
local notation "e" => BoundaryFiberHodge.reduction M.R x
local notation "w" => Cartesian.lift M.C x (along g x) rfl
local notation "q" => map A M.R
local notation "m" => cut M.I
local notation "y" => along g x

theorem qualifies (h:At p i y):Qualifies M.R M.I x:=by
  refine ⟨(M.C.bound _ _ rfl).mp h.1,detect _ ?_⟩
  have z:=h.2.pull w _ (fun b hb=>(M.C.marked x _ rfl b).mpr hb)
  exact z.pull e _ (fun b hb=>(BoundaryFiberHodge.marked M.R M.I x b).mpr hb)

omit [Algebra.FiniteType ℂ A][LocallyOfFiniteType S.hom] in
include M in
theorem wholly (h:Rational (fiber p y) ∅):At p i y:=by
  have z:Rational (affine K) (range (along (cut (⊤:Ideal K)))):=
    (h.pull w ∅ Subset.rfl).pull e _ (Set.empty_subset _)
  have t:Ordinary (⊤:Ideal K):=(BoundaryPointBranches.ordinary _).mp (detect _ z)
  exact ⟨(M.C.bound _ _ rfl).mpr (BoundaryFiberHodge.dimension _ _ t),h.mono (Set.empty_subset _)⟩

end d81rat

end
end SharpPeriods.BoundaryChartModel
