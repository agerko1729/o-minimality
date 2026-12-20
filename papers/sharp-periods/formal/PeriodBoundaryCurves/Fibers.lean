module

public import PeriodBoundaryCurves.Curves

@[expose] public section

/-!
# Every labeled fiber is a topological affine pinching of its normalization
-/

namespace SharpPeriods.BoundaryCurves

open Set Function Filter Topology CategoryTheory AlgebraicGeometry RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## The canonical mixed structures from actual affine normalizations
-/

section d33fiber

open scoped Classical AlgebraicGeometry Schemes AffineRings
open DeligneNormalization DeligneRationalCurves
open DeligneLineBetti (atPoint)
open BoundaryPinching (Labeled)
variable {S X:Type}[TopologicalSpace S][TopologicalSpace X]{n m:ℕ}{A:MarkedMotion.Family S n m}
  {G:Family S X}(q:Labeled A G)(x:S)

abbrev poles := DeligneLineHodge.poles (A.distinct x)
abbrev marks := DeligneLineHodge.marks (A.distinct x)
variable (R:Type)[CommRing R][Algebra ℂ R]

/-- A fiber presentation by an affine curve, with its normalization diagram.
The auxiliary marking is the full preimage of a closed locus containing the conductor locus. -/
structure AffineModel where
  I : Ideal R
  f : R →ₐ[ℂ] (poles (A:=A) x).Ring
  normalizes : Normalizes f
  covers : Covers f I
  support : ∀z,(atPoint _ z).comp f∈AffineRings.V I ↔ z∈MarkedLine.marks (A.a x) (A.b x)
  h : G.bundle.space x≃ₜPoints R
  commutes : ∀z,h (q.f x z)=Schemes.specMap ((atPoint _ z).comp f)

namespace AffineModel
variable {q x R}(C:AffineModel q x R)

def normal : DeligneNormalizedLine.Model C.I :=
  ⟨n,m,_,marks (A:=A) x,C.f,C.normalizes,C.covers,C.support⟩
abbrev V:=C.h '' Labeled.small (B:=G) x

theorem large_mark (z:G.bundle.space x) : z∈q.big x ↔ C.h z∈locus C.I:=by
  obtain ⟨v,rfl⟩:=q.onto x z
  rw [q.hits,C.commutes,show locus C.I=DeligneModification.mark (Schemes.cut C.I) from rfl,
    cut_iff,C.support]
  rfl
theorem small_mark (z:G.bundle.space x) : z∈Labeled.small (B:=G) x ↔ C.h z∈C.V :=
  ⟨fun h=>⟨z,h,rfl⟩,fun ⟨_,h,he⟩=>C.h.injective he ▸ h⟩
def large : Large C.V :=
  ⟨C.I,C.normal,fun _ ⟨z,h,he⟩=>he ▸ (C.large_mark z).mp (q.inside x h)⟩

def enlarged : q.markedPair.pair x≅DeligneExcision.pair (locus C.I) := DeligneExcision.iso C.h C.large_mark
def original : G.pair x≅DeligneExcision.pair C.V := (G.iso x).trans (DeligneExcision.iso C.h C.small_mark)

theorem first : q.normalize.pair x≫C.enlarged.hom=C.normal.arrow := by
  rw [q.normal_eq]
  have hv (z:A.bundle.space x):C.h (q.f x z)=C.normal.arrow.hom.right z :=
    (C.commutes z).trans (C.normal.eval z).symm
  ext z
  · exact Subtype.ext (hv z.val)
  exact hv z

theorem second : q.addMarks.pair x≫C.enlarged.hom=C.original.hom≫C.large.arrow := by
  rw [q.add_eq]
  ext <;> rfl
end AffineModel

end d33fiber

/-!
## Compatibility with the intrinsic mixed Tate filtration of a singular rational curve
-/

section d33compat

open scoped Classical AlgebraicGeometry Schemes AffineRings
open DeligneNormalization DeligneRationalCurves
open DeligneLineBetti (atPoint)
open BoundaryPinching (Labeled)
variable {S X:Type}[TopologicalSpace S][TopologicalSpace X]{n m:ℕ}{A:MarkedMotion.Family S n m}
  {G:Family S X}(q:Labeled A G)(x:S)
variable (R:Type)[CommRing R][Algebra ℂ R]
namespace AffineModel
variable {q x R}(C:AffineModel q x R)

abbrev compare := backward 1 C.original
theorem through (u:Cohomology (DeligneNormalizedLine.pair C.I) 1) :
    q.field 1 x ((C.normal.compare 1) u)=C.compare (C.large.push u) := by
  have he:(C.normal.compare 1) u=q.compare 1 x ((backward 1 C.enlarged) u):=by
    change pull 1 C.normal.arrow u=_
    rw [←C.first]
    exact BettiModel.compound _ _ _ _
  have he' : pull 1 (q.addMarks.pair x) ((backward 1 C.enlarged) u)=C.compare (C.large.push u) :=
    (BettiModel.compound _ _ _ _).symm.trans ((congrArg (fun r=>pull 1 r u) C.second).trans
      (BettiModel.compound _ _ _ _))
  rw [he,q.projects]
  exact he'

theorem subspace (H:Submodule ℂ (A.space.V 1 x)) :
    ((DeligneTransport.pull (C.normal.compare 1) H).map C.large.push).map C.compare.toLinearMap=
      H.map (q.field 1 x) := by
  ext y
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨_,hu,C.through u⟩
  rintro ⟨u,hu,rfl⟩
  obtain ⟨a,rfl⟩:=(C.normal.compare 1).surjective u
  exact ⟨_,⟨a,hu,rfl⟩,(C.through a).symm⟩

theorem filters (E:Chart R)(k:ℤ) :
    ((intrinsic E C.large.finite).W k).map C.compare.toLinearMap=
      ((DeligneLineHodge.mixed (A.distinct x)).W k).map (q.field 1 x) ∧
    ((intrinsic E C.large.finite).F k).map C.compare.toLinearMap=
      ((DeligneLineHodge.mixed (A.distinct x)).F k).map (q.field 1 x) := by
  rw [computed E _ C.large]
  exact ⟨C.subspace _,C.subspace _⟩
end AffineModel

end d33compat

/-!
## Every labeled fiber is a topological affine pinching of its normalization
-/

section d33pinch

open scoped Classical AlgebraicGeometry Schemes AffineRings
open DeligneNormalization DeligneRationalCurves
open DeligneLineBetti (atPoint)
open BoundaryPinching (Labeled)
variable {S X:Type}[TopologicalSpace S][TopologicalSpace X]{n m:ℕ}{A:MarkedMotion.Family S n m}
  {G:Family S X}(q:Labeled A G)(x:S)

open DeligneNormalizedLine
open Schemes (affine along specMap)
variable {R:Type}[CommRing R][Algebra ℂ R]{I:Ideal R}(E:Model I)

theorem model_map : (chart E).image=along (specMap E.f) ∘ homeomorph E.poles :=
  funext fun _=>Schemes.spec_comp _ _
theorem model_proper : IsProperMap (chart E).image := by
  let _:=E.poles.smooth
  let _:=affine_type E.poles.Ring
  let _:=fin _ E.birational
  rw [model_map]
  exact (BaseChange.Ultra.proper _).comp (homeomorph E.poles).isProperMap

theorem model_same {z w:E.L} (h:(chart E).image z=(chart E).image w) :
    z=w ∨ z∈MarkedLine.marks E.poles.a E.marks.b ∧ w∈MarkedLine.marks E.poles.a E.marks.b := by
  by_cases hv:(chart E).image w∈locus I
  · right
    have hz:(chart E).image z∈locus I:=h.symm ▸ hv
    exact ⟨(E.support z).mp ((cut_iff I _).mp hz),(E.support w).mp ((cut_iff I _).mp hv)⟩
  left
  apply (homeomorph E.poles).injective
  have e:=off E.f I E.birational.inj E.covers _ hv
  exact e.unique ((congrFun (model_map E) z).symm.trans h) (congrFun (model_map E) w).symm

abbrev ring := DelignePinchedCurves.same (marks (A:=A) x) (q.tag x)
abbrev normalized := DelignePinchedCurves.pinched (marks (A:=A) x) (q.tag x)
abbrev picture := (chart (normalized q x)).image

theorem tags (i j:Fin (m+1)) : picture q x ((A.distinct x).mark i)=picture q x ((A.distinct x).mark j) ↔
    q.tag x i=q.tag x j := by
  change specMap (DelignePinchedCurves.char (marks (A:=A) x) (q.tag x) i)=specMap (DelignePinchedCurves.char (marks (A:=A) x) (q.tag x) j) ↔ _
  rw [Schemes.spec_inj.eq_iff,DelignePinchedCurves.equal]

theorem pattern (z w:A.bundle.space x) : q.f x z=q.f x w ↔ picture q x z=picture q x w:=by
  constructor
  · intro h
    rcases (q.same _ _ _).mp h with rfl|⟨i,j,hi,hj,_⟩
    · rfl
    have a:z=(A.distinct x).mark i:=Subtype.ext hi
    have b:w=(A.distinct x).mark j:=Subtype.ext hj
    subst z;subst w
    exact (tags q x i j).mpr h
  intro h
  rcases model_same (normalized q x) h with rfl|⟨⟨i,hi⟩,⟨j,hj⟩⟩
  · rfl
  have a:z=(A.distinct x).mark i:=Subtype.ext hi
  have b:w=(A.distinct x).mark j:=Subtype.ext hj
  subst z;subst w
  exact (tags q x i j).mp h

theorem pinching : ∃v:G.bundle.space x≃ₜPoints (ring q x),∀z,v (q.f x z)=picture q x z:=by
  refine BoundaryPinching.descend (q.toCover.fiber x) ?_ (Homeomorph.refl _) (pattern q x)
  exact BoundaryPinching.quotient (model_proper (normalized q x)) (chart _).onto

def pinched : AffineModel q x (ring q x) where
  I:=DelignePinchedCurves.ideal (marks (A:=A) x) (ring q x)
  f:=(normalized q x).f
  normalizes:=(normalized q x).birational
  covers:=(normalized q x).covers
  support:=(normalized q x).support
  h:=(pinching q x).choose
  commutes:=(pinching q x).choose_spec

end d33pinch

end
end SharpPeriods.BoundaryCurves
