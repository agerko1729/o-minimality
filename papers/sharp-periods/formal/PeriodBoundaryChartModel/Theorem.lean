module

public import PeriodBoundaryChartModel.Model

@[expose] public section

/-!
# Equivalence with the minimal-prime test in every affine model
-/

namespace SharpPeriods.BoundaryChartModel

open Set Function Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Testing all closed integral subcurves is equivalent to testing only the irreducible components
-/

section d81iff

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

open CategoryTheory.Limits (pullback)
open AlgebraicGeometry.Scheme (ΓSpecIso)

theorem Rational.reflect {U:Set (Point S)}(h:Rational S U)
    (e:S⟶X)[IsClosedImmersion e.left][AlgebraicGeometry.Surjective e.left]
    (V:Set (Point X))(v:U⊆along e ⁻¹' V):Rational X V:=by
  intro R _ _ _ _ f _ t
  have :AlgebraicGeometry.IsReduced (affine R).left:=inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of R)))
  have:=isIso_of_isClosedImmersion_of_surjective (pullback.fst f.left e.left)
  let m:=inv (pullback.fst f.left e.left)≫pullback.snd f.left e.left
  have eqn:m≫e.left=f.left:=by dsimp only [m];rw [Category.assoc,←pullback.condition,IsIso.inv_hom_id_assoc]
  let a:affine R⟶S:=Over.homMk m (by rw [←e.w,←Category.assoc,eqn,f.w])
  have k:a≫e=f:=Over.OverMorphism.ext eqn
  have :IsClosedImmersion a.left:=inferInstanceAs (IsClosedImmersion m)
  apply h R a
  intro s
  apply t
  rw [←k,Schemes.along_comp]
  rintro _ ⟨u,rfl⟩
  exact v (s ⟨u,rfl⟩)

theorem onto {R:Type}[CommRing R][Algebra ℂ R](f:A→ₐ[ℂ]R)
    [IsClosedImmersion (specMap f).left]:Function.Surjective f:=by
  let k:=CommRingCat.ofHom f.toRingHom
  have :IsClosedImmersion (Spec.map k):=inferInstanceAs (IsClosedImmersion (specMap f).left)
  let a:=ΓSpecIso (CommRingCat.of A)
  let b:=ΓSpecIso (CommRingCat.of R)
  have h:k≫b.inv=a.inv≫(Spec.map k).appTop:=Scheme.ΓSpecIso_inv_naturality k
  have u:Function.Surjective (a.inv≫(Spec.map k).appTop):=
    (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map k)).2.comp
      (ConcreteCategory.bijective_of_isIso a.inv).2
  rw [←h] at u
  intro w
  obtain ⟨z,hz⟩:=u (b.inv w)
  exact ⟨z,(ConcreteCategory.bijective_of_isIso b.inv).1 hz⟩

theorem criterion [Algebra.FiniteType ℂ A](I:Ideal A)(t:DeligneCurveDimension.Small (affine A)):
    Rational (affine A) (range (along (cut I))) ↔ Good ℂ I:=by
  have h:Ring.KrullDimLE 1 A:=by
    apply Ring.krullDimLE_iff.mpr
    rw [←PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact t
  refine ⟨detect I,fun s R _ _ _ _ f _ c=>?_⟩
  let u:=Schemes.algebraMapOf f
  have v:specMap u=f:=Schemes.spec_recover _
  have :IsClosedImmersion (specMap u).left:=by rw [v];infer_instance
  let p:=RingHom.ker u
  have d:¬I≤p:=by
    intro b
    apply c
    rw [←v]
    rintro _ ⟨y,rfl⟩
    obtain ⟨w,rfl⟩:=(Schemes.affineHomeo R).surjective y
    change specMap w≫specMap u∈DeligneModification.mark (cut I)
    rw [←Schemes.spec_comp,DeligneNormalization.cut_iff]
    intro z hz
    change w (u z)=0
    rw [show u z=0 from b hz,map_zero]
  have m:Small ℂ (A⧸p):=by
    rcases Ring.krullDimLE_one_iff.mp h p (RingHom.ker_isPrime u) with z|z
    · exact s p z d
    exact .inl (BoundaryPointBranches.maximal p z)
  let b:=Ideal.quotientKerAlgEquivOfSurjective (onto u)
  exact m.transfer (RingEquiv.refl ℂ) b.toRingEquiv b.commutes

end d81iff

/-!
## Equivalence with the minimal-prime test in every affine model
-/

section d81end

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
variable [Algebra.FiniteType ℂ A][LocallyOfFiniteType S.hom] (g:affine A⟶S)
    (M:Model p i g)(x:Pt A)
local notation "K" => Q M.R x
local notation "e" => BoundaryFiberHodge.reduction M.R x
local notation "w" => Cartesian.lift M.C x (along g x) rfl
local notation "q" => map A M.R
local notation "m" => cut M.I
local notation "y" => along g x


theorem iff_model:At p i y ↔ Qualifies M.R M.I x:=by
  refine ⟨qualifies p i g M x,fun t=>⟨(M.C.bound _ _ rfl).mpr t.1,?_⟩⟩
  let I:=M.I.map (quot M.R x).toRingHom
  have z:=(criterion I ((BoundaryFiberHodge.dimensions M.R x).mp t.1)).mpr t.2
  have :AlgebraicGeometry.Surjective (e).left:=⟨BoundaryFiberHodge.surjective M.R x⟩
  have a:=z.reflect e (range (along (fiberMap q x m))) (fun b hb=>(BoundaryFiberHodge.marked M.R M.I x b).mp hb)
  exact a.reflect w _ (fun b hb=>(M.C.marked x _ rfl b).mp hb)

omit [Algebra.FiniteType ℂ A][LocallyOfFiniteType S.hom] in
theorem whole_iff:Rational (fiber p y) ∅ ↔ Ordinary (⊤:Ideal K):=by
  constructor
  · intro h
    exact (BoundaryPointBranches.ordinary _).mp (detect _ ((h.pull w ∅ Subset.rfl).pull e _ (Set.empty_subset _)))
  intro h
  have z:=(criterion _ (BoundaryCurveHodge.dimension h)).mpr ((BoundaryPointBranches.ordinary _).mpr h)
  have :AlgebraicGeometry.Surjective (e).left:=⟨BoundaryFiberHodge.surjective M.R x⟩
  have a:Rational (affine K) ∅:=z.mono (by
    intro b hb
    obtain ⟨q',rfl⟩:=(Schemes.affineHomeo K).surjective b
    have h':q' 1=0:=(DeligneNormalization.cut_iff ⊤ q').mp hb trivial
    exact (one_ne_zero (map_one q' ▸ h')).elim)
  exact (a.reflect e ∅ Subset.rfl).reflect w ∅ Subset.rfl

def Claims:Prop:=∀{S X Y:Schemes.Space} (p:X⟶S)(i:Y⟶X)
    [LocallyOfFiniteType S.hom][LocallyOfFiniteType X.hom][IsAffineHom p.left][IsClosedImmersion i.left]
    {A:Type}[CommRing A][Algebra ℂ A][Algebra.FiniteType ℂ A](g:affine A⟶S),Nonempty (Model p i g) ∧
    ∀(M:Model p i g)(x:Pt A),(At p i (along g x) ↔ Qualifies M.R M.I x) ∧
    (Rational (fiber p (along g x)) ∅ ↔ Ordinary (⊤:Ideal (Q M.R x))) ∧
    (Rational (fiber p (along g x)) ∅ → At p i (along g x))

theorem verified:Claims:=fun p i _ _ _ _ _ _ _ _ g=>⟨model p i g,fun M x=>
  ⟨iff_model p i g M x,whole_iff p i g M x,wholly p i g M x⟩⟩

end d81end

end
end SharpPeriods.BoundaryChartModel
