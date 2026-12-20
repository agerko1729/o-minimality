module

public import PeriodDeligneGeometricCurves
public import PeriodDeligneVaryingSingularities

@[expose] public section

/-! # Proper morphisms and uniqueness off the exceptional set survive base change -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveQuotients
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
open DeligneCurveDimension (Small)
open DeligneSystems (Admissible)
open DeligneFiberSystems (system)
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict)
open DeligneCurveBase (Curves structureOn)
variable {S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    {K L:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]
    (g:affine K⟶S) (t:affine L⟶affine K)

open DeligneCurveLocalization (model SmallFibers ofBase descends)
open DeligneCurveSources (start length)
open IntrinsicFibers (Product)

open DeligneCurveStratification (Works Stratified Concludes)
open DeligneIsotrivialPairs (Isotrivial)
open DeligneGeometry (Mixed)
open DeligneSystems (index Identifies)

open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (joint)
open DeligneClosedSupports (immersion)
variable {ι:Type} {U:ι→Space} (f:∀a,U a⟶X) {Z:Space} (j:Z⟶X)
omit [LocallyOfFiniteType S.hom] [CompactSpace S.left] [LocallyOfFiniteType X.hom] [CompactSpace X.left]
omit [IsClosedImmersion i.left]
variable {T:Space} (q:T⟶S)
theorem proper [IsProper j.left] : IsProper (pullMap p q j).left:=by
  have h:IsPullback (pr₂ (j≫p) q).left (pr₁ (j≫p) q).left q.left (j≫p).left :=
    (IsPullback.of_hasPullback _ _).flip
  have k:IsPullback (pr₂ p q).left (pr₁ p q).left q.left p.left :=
    (IsPullback.of_hasPullback _ _).flip
  have a:(pullMap p q j).left≫(pr₁ p q).left=(pr₁ (j≫p) q).left≫j.left:=
    congrArg Over.Hom.left (pullMap_fst ..)
  have b:IsPullback (pullMap p q j).left (pr₁ (j≫p) q).left (pr₁ p q).left j.left:=by
    apply IsPullback.of_right _ a k
    rw [←Over.comp_left,pullMap_snd]
    exact h
  exact MorphismProperty.of_isPullback (P:=@IsProper) b.flip inferInstance

theorem unique (h:UniqueAway (joint f) (range (along i) ∪ range (along j))) :
    UniqueAway (joint (fun a=>pullMap p q (f a)))
      (range (along (pullMap p q i)) ∪ range (along (pullMap p q j))) := by
  intro y hy
  have w:along (pr₁ p q) y∉range (along i)∪range (along j):=fun t=>
    hy (t.imp (pull_mem p q i y).mpr (pull_mem p q j y).mpr)
  obtain ⟨⟨a,x⟩,d,u⟩:=h _ w
  change x≫f a=y≫pr₁ p q at d
  have s:x≫(f a≫p)=(y≫pr₂ p q)≫q:=by
    rw [←Category.assoc,d,Category.assoc,IntrinsicFibers.condition,Category.assoc]
  let z:=join (f a≫p) q x (y≫pr₂ p q) s
  have v:z≫pullMap p q (f a)=y:=by
    apply pull_ext p q
    · rw [Category.assoc,pullMap_fst,←Category.assoc,show z≫pr₁ (f a≫p) q=x from join_fst ..,d]
    rw [Category.assoc,pullMap_snd,show z≫pr₂ (f a≫p) q=_ from join_snd ..]
  refine ⟨⟨a,z⟩,v,?_⟩
  rintro ⟨b,t⟩ e
  change t≫pullMap p q (f b)=y at e
  have n:(t≫pr₁ (f b≫p) q)≫f b=y≫pr₁ p q:=by
    rw [Category.assoc,←pullMap_fst,←Category.assoc,e]
  have l:=u ⟨b,t≫pr₁ (f b≫p) q⟩ n
  have r:b=a:=congrArg Sigma.fst l
  subst b
  have g:t≫pr₁ (f a≫p) q=x:=eq_of_heq (Sigma.mk.inj l).2
  congr 1
  apply pull_ext (f a≫p) q
  · rw [g,show z≫pr₁ (f a≫p) q=x from join_fst ..]
  rw [←pullMap_snd,←Category.assoc,←Category.assoc,e,v]

end SharpPeriods.DeligneCurveQuotients


end

/-! ## Closed exceptional loci and fiberwise finite additional marks -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveQuotients
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
open DeligneCurveDimension (Small)
open DeligneSystems (Admissible)
open DeligneFiberSystems (system)
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict)
open DeligneCurveBase (Curves structureOn)
variable {S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    {K L:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]
    (g:affine K⟶S) (t:affine L⟶affine K)

open DeligneCurveLocalization (model SmallFibers ofBase descends)
open DeligneCurveSources (start length)
open IntrinsicFibers (Product)

open DeligneCurveStratification (Works Stratified Concludes)
open DeligneIsotrivialPairs (Isotrivial)
open DeligneGeometry (Mixed)
open DeligneSystems (index Identifies)

open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (joint)
open DeligneClosedSupports (immersion)
variable {ι:Type} {U:ι→Space} (f:∀a,U a⟶X) {Z:Space} (j:Z⟶X)
def FiniteAway : Prop:=∀x:Point S,
    (range (along (fiberMap p x j)) \ range (along (fiberMap p x i))).Finite
variable [IsClosedImmersion j.left]
omit [IsClosedImmersion j.left] in
theorem finite (r:FiniteAway p i j) (x:Character K) :
    (DeligneExceptional.pre (inclusion (model p i g).p (specMap x)) (range (along (pullMap p g j))) \
      (model p i g).mark x).Finite:=by
  let e:=pointHomeo (Canonical.iso p g (specMap x))
  refine ((r _).preimage e.injective.injOn).subset fun y a=>?_
  exact ⟨(Canonical.relative p j g (specMap x) y).mp ((fiber_mem ..).mpr a.1),
    (Canonical.relative p i g (specMap x) y).not.mp a.2⟩

variable [∀a,LocallyOfFiniteType (U a).hom] [∀a,CompactSpace (U a).left]
abbrev source (a:ι) := model (f a≫p) (𝟙 (U a)) g
def cover (r:FiniteAway p i j) (h:UniqueAway (joint f) (range (along i)∪range (along j))) :
    DeligneUnmarkedDescent.Cover (model p i g) (source p g f) where
  f a:=pullMap p g (f a)
  square a:=pullMap_snd p g (f a)
  exception:=range (along (pullMap p g j))
  closed:=immersion (pullMap p g j)
  finite:=finite p i g j r
  outside:=unique p i f j g h

variable [SmallFibers p] [Finite ι] [∀a,IsProper (f a).left]
    (r:FiniteAway p i j) (h:UniqueAway (joint f) (range (along i)∪range (along j)))
    (d:∀a,Isotrivial (f a≫p)) (w:∀a (x:Point S),Nonempty (Point (Schemes.fiber (f a≫p) x)))
include d w r h
theorem affine_result : DeligneFixedCurves.Concludes (model p i g) := by
  let T:=cover p i g f j r h
  have m (a:ι) : IsProper (T.f a).left:=proper p (f a) g
  have v (a:ι) : IsSeparated (source p g f a).p.left:=by
    have : IsSeparated (f a≫p).left:=inferInstanceAs (IsSeparated ((f a).left≫p.left))
    exact inferInstanceAs (IsSeparated (Limits.pullback.snd (f a≫p).left g.left))
  have z (a:ι) (x:Character K) : Nonempty (Point ((source p g f a).top x)):=
    (w a (along g (specMap x))).map (along (Canonical.iso (f a≫p) g (specMap x)).inv)
  exact DeligneVaryingSingularities.covered T (fun a=>DeligneIsotrivialPairs.pullback _ (d a) g) z

end SharpPeriods.DeligneCurveQuotients


end

/-! ## Intrinsic geometric systems for quotient families with moving singular identifications -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveQuotients
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
open DeligneCurveDimension (Small)
open DeligneSystems (Admissible)
open DeligneFiberSystems (system)
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict)
open DeligneCurveBase (Curves structureOn)
variable {S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    {K L:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L]
    (g:affine K⟶S) (t:affine L⟶affine K)

open DeligneCurveLocalization (model SmallFibers ofBase descends)
open DeligneCurveSources (start length)
open IntrinsicFibers (Product)

open DeligneCurveStratification (Works Stratified Concludes)
open DeligneIsotrivialPairs (Isotrivial)
open DeligneGeometry (Mixed)
open DeligneSystems (index Identifies)

open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (joint)
open DeligneClosedSupports (immersion)
variable {ι:Type} {U:ι→Space} (f:∀a,U a⟶X) {Z:Space} (j:Z⟶X)
variable [IsClosedImmersion j.left] [∀a,LocallyOfFiniteType (U a).hom] [∀a,CompactSpace (U a).left]
    [SmallFibers p] [Finite ι] [∀a,IsProper (f a).left]
    (r:FiniteAway p i j) (h:UniqueAway (joint f) (range (along i)∪range (along j)))
    (d:∀a,Isotrivial (f a≫p)) (w:∀a (x:Point S),Nonempty (Point (Schemes.fiber (f a≫p) x)))
include d w r h in
theorem stratified : Concludes p i := by
  have t:Generic (Works p i) (Supports p i):=fun V a=>DeligneCurveStratification.lift p i V a
    (affine_result p i V.enter f j r h d w)
  refine ⟨inferInstance,?_⟩
  intro H u
  obtain ⟨D,v⟩:=t.partition (selectable p i) ⊤ u
  exact ⟨D,fun T s=>⟨(v T s).1,(v T s).2.2⟩⟩

def Claims:=∀{S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left]
    {ι:Type} {U:ι→Space} (f:∀a,U a⟶X) {Z:Space} (j:Z⟶X)
    [IsClosedImmersion j.left] [∀a,LocallyOfFiniteType (U a).hom] [∀a,CompactSpace (U a).left]
    [SmallFibers p] [Finite ι] [∀a,IsProper (f a).left],
    FiniteAway p i j → UniqueAway (joint f) (range (along i)∪range (along j)) →
    (∀a,Isotrivial (f a≫p)) → (∀a (x:Point S),Nonempty (Point (Schemes.fiber (f a≫p) x))) →
    Concludes p i ∧ DeligneGeometricCurves.Output p i
theorem verified:Claims:=by
  intro _ _ _ _ _ _ _ p i _ _ _ f _ j _ _ _ _ _ _ r h d w
  have e:=stratified p i f j r h d w
  exact ⟨e,DeligneGeometricCurves.result p i e⟩
end SharpPeriods.DeligneCurveQuotients
