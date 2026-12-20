module

public import PeriodPureGraphDescent
public import PeriodBoundaryRational.Pair

@[expose] public section

/-! # The scheme complement and its presentation after ordering the punctures -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureUnordered
open Schemes (Space Point along pull pr₁ pr₂ pullMap)
open GeometricPeriods (Pair)
open IntrinsicFibers (Product)
open ProjectiveMotion (base target ambient graph Distinct)
open PureGraphCurves (Open)
open OrderedMarks (Splitting)
open PureGraphDescent (Absolute Models)
open scoped Schemes
variable {S T L U V X Z:Space} {p:L⟶S}{n:ℕ}

def Omits (j:U⟶L)(i:Z⟶L):=range (along j)=(range (along i))ᶜ

theorem over_range (p:L⟶S)(g:T⟶S)(j:U⟶L):range (along (pullMap p g j))=(along (pr₁ p g)) ⁻¹' range (along j):=by
  ext y
  exact (Schemes.geometric p j g).relative (along (pr₂ p g) y) y rfl

theorem Omits.pull {j:U⟶L}{i:Z⟶L}(l:Omits j i) (p:L⟶S)(g:T⟶S):Omits (pullMap p g j) (pullMap p g i):=by
  rw [Omits,over_range,over_range,l,preimage_compl]

theorem cartesian (p:L⟶S)(g:T⟶S)(j:U⟶L):
    IsPullback (pullMap p g j).left (pr₁ (j≫p) g).left (pr₁ p g).left j.left:=by
  have q:IsPullback (pr₂ p g).left (pr₁ p g).left g.left p.left:=(IsPullback.of_hasPullback _ _).flip
  have r:=congrArg Over.Hom.left (Schemes.pullMap_fst p g j)
  apply IsPullback.of_right _ r q
  rw [←Over.comp_left,Schemes.pullMap_snd,←Over.comp_left]
  exact (IsPullback.of_hasPullback _ _).flip

theorem immersion (p:L⟶S)(g:T⟶S)(j:U⟶L)[IsOpenImmersion j.left]:IsOpenImmersion (pullMap p g j).left:=
  IsOpenImmersion.of_isPullback (cartesian p g j).flip inferInstance

end SharpPeriods.PureUnordered
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureUnordered
open Schemes (Space Point along pull pr₁ pr₂ pullMap)
open GeometricPeriods (Pair)
open IntrinsicFibers (Product)
open ProjectiveMotion (base target ambient graph Distinct)
open PureGraphCurves (Open)
open OrderedMarks (Splitting)
open PureGraphDescent (Absolute Models)
open scoped Schemes
variable {S T L U V X Z:Space} {p:L⟶S}{n:ℕ}

variable (d:Product p X)(j:U⟶L)[IsOpenImmersion j.left](i:Z⟶L)(l:Omits j i)
  (b:Fin n→(S⟶X))(h:d.Above i b)

def parts:Open b U where
  i:=j≫d.iso.hom
  immersion:=by rw [Over.comp_left];infer_instance
  image:=by
    rw [show along (j≫d.iso.hom)=along d.iso.hom ∘along j from funext fun x=>(Category.assoc _ _ _).symm,
      range_comp,l]
    ext y
    obtain ⟨w,rfl⟩:=(Schemes.pointHomeo d.iso).surjective y
    erw [(Schemes.pointHomeo d.iso).injective.mem_set_image]
    apply not_congr
    change w∈range (along i) ↔along d.iso.hom w∈⋃j,range (along (graph (b j)))
    rw [h w,PureGraphCurves.meets]
    change _ ↔ (d.points w).2∈PureGraphCurves.missing b (d.points w).1
    rw [d.components,PureGraphCurves.missing,PureGraphBundle.zone,image_univ]
    rfl

theorem coordinate:(parts d j i l b h).p=j≫p:=by
  change (j≫d.iso.hom)≫base S X=j≫p
  rw [Category.assoc,d.first]

variable (B:Splitting (i≫p) n)
abbrev punctures:=IsotrivialCurves.b d i B
def order:Open (punctures d i B) (pull (j≫p) B.g):=
  letI:=immersion p B.g j
  parts (d.pull B.g) _ _ (l.pull p B.g) _ (IsotrivialCurves.incidence d i B)

theorem proj:(order d j i l B).p=pr₂ (j≫p) B.g:=by
  have:=immersion p B.g j
  exact (coordinate _ _ _ _ _ _).trans (Schemes.pullMap_snd p B.g j)

end SharpPeriods.PureUnordered
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureUnordered
open Schemes (Space Point along pull pr₁ pr₂ pullMap)
open GeometricPeriods (Pair)
open IntrinsicFibers (Product)
open ProjectiveMotion (base target ambient graph Distinct)
open PureGraphCurves (Open)
open OrderedMarks (Splitting)
open PureGraphDescent (Absolute Models)
open scoped Schemes
variable {S T L U V X Z:Space} {p:L⟶S}{n:ℕ}

variable (i:Z⟶L)[IsClosedImmersion i.left]
def opens:L.left.Opens:=⟨(range i.left)ᶜ,i.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩
abbrev scheme:Space:=Over.mk ((opens i).ι ≫ L.hom)
def inclusion:scheme i⟶L:=Over.homMk (opens i).ι rfl
instance opened:IsOpenImmersion (inclusion i).left:=inferInstanceAs (IsOpenImmersion (opens i).ι)

variable [LocallyOfFiniteType L.hom]
instance finite:LocallyOfFiniteType (scheme i).hom:=by rw [←(inclusion i).w];infer_instance
instance compact [CompactSpace L.left]:CompactSpace (scheme i).left:=by
  have:=Strata.noetherian L
  exact isCompact_univ_iff.mp ((opens i).ι.isOpenEmbedding.isEmbedding.isCompact_iff.mpr
    (TopologicalSpace.NoetherianSpace.isCompact _))
theorem removed:Omits (inclusion i) i:=by
  have:LocallyOfFiniteType Z.hom:=by rw [←i.w];infer_instance
  rw [Omits,Schemes.closed_image i]
  ext x
  rw [Schemes.origin_mem,show (inclusion i).left=(opens i).ι from rfl,Scheme.Opens.range_ι]
  rfl

end SharpPeriods.PureUnordered
