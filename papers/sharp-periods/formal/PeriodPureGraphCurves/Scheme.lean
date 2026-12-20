module

public import PeriodPureOpenVariation
public import PeriodPureGraphBundle
public import PeriodIntrinsicFibers.Product

@[expose] public section

/-! # The complement of the closed algebraic graphs and its scheme fibers -/

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureGraphCurves
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open ProjectiveMotion (ambient base target product graph closedSet Distinct)
open PureGraphBundle (zone surface)
open PureCharts (SpaceOf)
open scoped Schemes
variable {S X:Space}{n:ℕ}[IsProper X.hom](b:Fin n→(S⟶X))

def opens : (ambient S X).left.Opens:=⟨(closedSet b:Set (ambient S X).left)ᶜ,(closedSet b).isClosed.isOpen_compl⟩
abbrev scheme:Space:=Over.mk ((opens b).ι ≫(ambient S X).hom)
def inclusion:scheme b⟶ambient S X:=Over.homMk (opens b).ι rfl
instance immersion:IsOpenImmersion (inclusion b).left:=inferInstanceAs (IsOpenImmersion (opens b).ι)

def motion:PureMoving.Labels (Point S) (SpaceOf X) (Fin n):=fun i=>⟨along (b i),Schemes.continuous_along _⟩
abbrev missing:=zone (motion b) univ

attribute [local instance] ProjectiveMotion.finite ProjectiveMotion.compact
variable [LocallyOfFiniteType S.hom]

instance finite:LocallyOfFiniteType (scheme b).hom:=by rw [←(inclusion b).w];infer_instance
instance compact [CompactSpace S.left]:CompactSpace (scheme b).left:=by
  have:=Strata.noetherian (ambient S X)
  exact isCompact_univ_iff.mp ((opens b).ι.isOpenEmbedding.isEmbedding.isCompact_iff.mpr
    (TopologicalSpace.NoetherianSpace.isCompact _))

theorem removed:range (along (inclusion b))=(⋃j,range (along (graph (b j))))ᶜ:=by
  have e:Schemes.origin ⁻¹' (closedSet b:Set (ambient S X).left)=⋃j,range (along (graph (b j))):=by
    change Schemes.origin ⁻¹' (⋃j,range (graph (b j)).left)=_
    rw [preimage_iUnion]
    exact iUnion_congr fun j=>(Schemes.closed_image (graph (b j))).symm
  ext x
  rw [Schemes.origin_mem,show (inclusion b).left=(opens b).ι from rfl,Scheme.Opens.range_ι,←e]
  rfl

omit [IsProper X.hom][LocallyOfFiniteType S.hom] in
theorem meets (x:Point (ambient S X)):x∈⋃j,range (along (graph (b j))) ↔
    ((product S X) x).2∈missing b ((product S X) x).1:=by
  rw [mem_iUnion]
  constructor
  · rintro ⟨j,y,rfl⟩
    rw [ProjectiveMotion.components]
    exact ⟨j,mem_univ _,rfl⟩
  rintro ⟨j,_,l⟩
  exact ⟨j,((product S X) x).1,(product S X).injective ((ProjectiveMotion.components _ _).trans (Prod.ext rfl l))⟩

end SharpPeriods.PureGraphCurves
end

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureGraphCurves
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open ProjectiveMotion (ambient base target product graph closedSet Distinct)
open PureGraphBundle (zone surface)
open PureCharts (SpaceOf)
open scoped Schemes
variable {S X:Space}{n:ℕ}{b:Fin n→(S⟶X)}
variable {Y:Space}

structure Open (b:Fin n→(S⟶X))(Y:Space) where
  i:Y⟶ambient S X
  [immersion:IsOpenImmersion i.left]
  image:range (along i)=(⋃j,range (along (graph (b j))))ᶜ

attribute [instance] Open.immersion

def complement [IsProper X.hom][LocallyOfFiniteType S.hom](b:Fin n→(S⟶X)):Open b (scheme b):=
  ⟨inclusion b,removed b⟩

namespace Open
variable (D:Open b Y)
abbrev p:=D.i ≫ base S X
abbrev f:=D.i ≫ target S X
abbrev chart:Point Y→Point S×Point X:=product S X ∘ along D.i

theorem first (y:Point Y):(D.chart y).1=along D.p y:=Category.assoc _ _ _
theorem second (y:Point Y):(D.chart y).2=along D.f y:=Category.assoc _ _ _

theorem range_chart:range D.chart=surface (motion b) univ:=by
  ext z
  obtain ⟨x,rfl⟩:=(product S X).surjective z
  change product S X x∈range (product S X ∘ along D.i) ↔_
  rw [range_comp,(product S X).injective.mem_set_image,D.image]
  exact not_congr (meets b x)

def points:Point Y≃ₜsurface (motion b) univ:=
  (((product S X).isEmbedding.comp (Schemes.along_embedding D.i).isEmbedding).toHomeomorph).trans
    (Homeomorph.setCongr D.range_chart)

abbrev fiberMap (s:Point S):=Schemes.inclusion D.p s ≫ D.f

theorem cartesian (s:Point S):IsPullback (Schemes.fiberMap (base S X) s D.i).left
    (Schemes.inclusion D.p s).left (Schemes.inclusion (base S X) s).left D.i.left:=by
  have q:IsPullback (Schemes.fiber (base S X) s).hom (Schemes.inclusion (base S X) s).left s.left (base S X).left:=
    (IsPullback.of_hasPullback _ _).flip
  have k:=congrArg Over.Hom.left (Schemes.fiberMap_fac (base S X) s D.i)
  apply IsPullback.of_right _ k q
  rw [(Schemes.fiberMap (base S X) s D.i).w,←Over.comp_left]
  exact (IsPullback.of_hasPullback _ _).flip

instance fiberOpen (s:Point S):IsOpenImmersion (D.fiberMap s).left:=by
  let A:IntrinsicFibers.Product (base S X) X:=⟨Iso.refl _,Category.id_comp _⟩
  let u:=Schemes.fiberMap (base S X) s D.i
  have:IsOpenImmersion u.left:=IsOpenImmersion.of_isPullback (D.cartesian s).flip inferInstance
  have e:u ≫ (A.fiberIso s).hom=D.fiberMap s:=by
    change u ≫Schemes.inclusion (base S X) s≫𝟙 _ ≫target S X=_
    rw [Category.id_comp,←Category.assoc,Schemes.fiberMap_fac,Category.assoc]
  rw [←e,Over.comp_left]
  infer_instance

variable [Smooth S.hom]
theorem appears (s:Point S)(x:Point (Schemes.fiber D.p s)):D.chart ((Schemes.fiberHomeo D.p s) x).val=(s,along (D.fiberMap s) x):=by
  let y:=Schemes.fiberHomeo D.p s x
  apply Prod.ext ((D.first y.val).trans y.prop)
  rw [D.second]
  exact Category.assoc x (Schemes.inclusion D.p s) D.f

theorem range_fiber (s:Point S):range (along (D.fiberMap s))=(missing b s)ᶜ:=by
  let A:=Schemes.fiberHomeo D.p s
  have w (x:Point (Schemes.fiber D.p s)):D.chart (A x).val=(s,along (D.fiberMap s) x):=
    D.appears s x
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    have q:=D.range_chart.le (mem_range_self (A x).val)
    rwa [w] at q
  intro l
  obtain ⟨a,h⟩:=D.range_chart.ge (show (s,y)∈surface (motion b) univ from l)
  obtain ⟨x,k⟩:=A.surjective ⟨a,(D.first _).symm.trans (congrArg Prod.fst h)⟩
  exact ⟨x,congrArg Prod.snd ((w x).symm.trans ((congrArg (fun z:{w:Point Y // along D.p w=s}=>D.chart z.val) k).trans h))⟩

end Open
end SharpPeriods.PureGraphCurves
