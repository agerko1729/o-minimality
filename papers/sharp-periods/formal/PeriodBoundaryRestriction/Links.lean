module

public import PeriodBoundaryIndex.Theorem

@[expose] public section

/-!
# Comparison for any stable base change of an algebraic pair
-/

namespace SharpPeriods.BoundaryRestriction

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Descent of the two tests with variable weight lists
-/

section d65trans

open scoped Classical Schemes AlgebraicGeometry
open Schemes (Point along)
open MixedInverseImage (base Rational Integral)
open HodgeWeights (Flag)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Same Wt)
open BoundaryMaps (Matches Agrees Source)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{P:Pair Y}{Q:Pair X}
    {i:X⟶Y}(C:GeometricComparison.Compatible P Q i)
  {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
    {l m:ℕ}{a b:ℕ→ℤ}{T:System P l a}{U:System Q m b}

def SameFlags (T:System P l a)(U:System Q m b):=
  (∀p,Agrees C (T.G p) (U.G p)) ∧ ∀p,Agrees C (Wt T p) (Wt U p)

theorem levels {V:System Q l a}(t:Matches C T V):SameFlags C T V:=by
  refine ⟨t.1,fun k x=>?_⟩
  rw [Submodule.comap_equiv_eq_map_symm]
  unfold Wt AdmissibleGraded.level
  simp only [Submodule.map_iSup]
  refine iSup_congr fun j=>iSup_congr fun _=>?_
  exact (t.2 _ x).trans (Submodule.comap_equiv_eq_map_symm _ _)

theorem same {V:System Q l a}(h:SameFlags C T U)(t:Matches C T V):Same U V:=
  ⟨funext fun k=>funext fun x=>(h.2 k x).trans (((levels C t).2 k x).symm),
   funext fun k=>funext fun x=>(h.1 k x).trans (t.1 k x).symm⟩

variable (t:Accepted T D)(u:Accepted U E)(r:Rational C)(h:SameFlags C T U)
include t u r h
theorem pulls:Both T D→Both U E:=by
  obtain ⟨A,p,v,g⟩:=BoundaryMaps.pull C E t r
  exact fun e=>(BoundaryIndex.both u v (same C h p)).mpr (g e)

theorem source [LocallyOfFiniteType i.left](e:Both U E):
    ∃A:Source T,range i.left=range A.map.left ∧ Both A.S A.E:=by
  obtain ⟨A,p,v,_⟩:=BoundaryMaps.pull C E t r
  exact ⟨⟨X,i,Q,s,E,_,C,v,p⟩,rfl,(BoundaryIndex.both u v (same C h p)).mp e⟩

end d65trans

/-!
## Integral comparisons with a family before imposing smoothness or stability
-/

section d65rep

open scoped Classical Schemes AlgebraicGeometry
open Schemes (Point along)
open MixedInverseImage (base Rational Integral)
open HodgeWeights (Flag)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Same Wt)
open BoundaryMaps (Matches Agrees Source)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{P:Pair Y}{Q:Pair X}
    {i:X⟶Y}(C:GeometricComparison.Compatible P Q i)
  {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
    {l m:ℕ}{a b:ℕ→ℤ}{T:System P l a}{U:System Q m b}
open Schemes (betti actual continuous_along)
open RelativeBetti (lattice)
open RelativeBetti.DiscMonodromy (points)
variable {L J S:Schemes.Space}[LocallyOfFiniteType S.hom](p:L⟶S)(j:J⟶L)(k:ℕ)

abbrev Fiber (x:Point S):=RelativeBetti.Cohomology (actual p j x) k
abbrev Field:=∀x,Submodule ℂ (Fiber p j k x)
structure Link (P:Pair Y)(u:C(Point Y,Point S)) where
  e:∀x,P.cycles x≃ₗ[ℂ]betti p j (u x) k
  transport:∀{x y}(γ:Path x y)(v w),P.Travels γ v w ↔
    Schemes.Travels p j k (γ.map u.continuous) (e x v) (e y w)
  integral:∀x,RationalHodge.Agrees (e x).symm.dualMap (P.lattice.carrier x) (lattice (actual p j (u x)) k)

def identity (P:Pair Y):Link P.p P.i P.degree P (ContinuousMap.id _) where
  e _:=LinearEquiv.refl _ _
  transport _ _ _:=Iff.rfl
  integral _ _:=Iff.rfl

namespace Link
variable {p j k}{u:C(Point Y,Point S)}{v:C(Point X,Point S)}
  (A:Link p j k P u)(B:Link p j k Q v)
abbrev dual (x:Point Y):MixedComparison.V P x≃ₗ[ℂ]Fiber p j k (u x):=(A.e x).symm.dualMap
def copy (Z:Field p j k):Flag P:=fun x=>(Z (u x)).comap (A.dual x).toLinearMap

theorem compatible (h:v=u.comp (points i)):
    ∃C:GeometricComparison.Compatible P Q i,Integral C ∧ ∀Z,Agrees C (A.copy Z) (B.copy Z):=by
  subst v
  let w:=fun x=>along i x
  let C':GeometricComparison.Compatible P Q i:=
    { toCycle:=fun x=>(B.e x).trans (A.e (w x)).symm
      along:=fun γ _ _ ht=>(A.transport _ _ _).mpr (by
        erw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
        exact (B.transport γ _ _).mp ht) }
  have e (x:Point X)(v:MixedComparison.V Q x):A.dual (w x) (base C' x v)=B.dual x v:=by
    ext z
    change v ((B.e x).symm (A.e (w x) ((A.e (w x)).symm z)))=_
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨C',fun x v=>?_,fun Z x=>?_⟩
  · exact ((A.integral (w x) _).symm.trans (iff_of_eq (congrArg (fun a=>a∈lattice (actual p j (u (w x))) k) (e x v)))).trans (B.integral x v)
  ext z
  change B.dual x z∈Z (u (w x)) ↔ A.dual (w x) (base C' x z)∈Z (u (w x))
  rw [e]
  rfl

end Link

end d65rep

/-!
## Comparison for any stable base change of an algebraic pair
-/

section d65pull

open scoped Classical Schemes AlgebraicGeometry
open Schemes (Point along)
open MixedInverseImage (base Rational Integral)
open HodgeWeights (Flag)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Same Wt)
open BoundaryMaps (Matches Agrees Source)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{P:Pair Y}{Q:Pair X}
    {i:X⟶Y}(C:GeometricComparison.Compatible P Q i)
  {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
    {l m:ℕ}{a b:ℕ→ℤ}{T:System P l a}{U:System Q m b}
open Schemes (betti actual continuous_along)
open RelativeBetti (lattice)
open RelativeBetti.DiscMonodromy (points)
variable {L J S:Schemes.Space}[LocallyOfFiniteType S.hom](p:L⟶S)(j:J⟶L)(k:ℕ)
open Schemes (pr₂ pullMap pull)
variable (g:Y⟶S)[LocallyOfFiniteType (pull p g).hom][CompactSpace (pull p g).left][IsClosedImmersion j.left]
abbrev Stable:=RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ p g) (pullMap p g j))
variable (s:Stable p j g)
def pair : Pair Y where
  X:=pull p g
  Y:=pull (j≫p) g
  p:=pr₂ p g
  i:=pullMap p g j
  degree:=k
  stable:=s

def chart:Link p j k (pair p j k g s) (points g) where
  e:=GeometricStrata.lin p j k g
  transport γ v w:=Schemes.base_travels p j k g γ v w
  integral x v:=by
    let a:=Schemes.pointIso (pr₂ p g) (pullMap p g j) x
    let b:=(Schemes.geometric p j g).iso x
    let c:=Schemes.pointIso p j (along g x)
    change RelativeBetti.pull k c.hom (RelativeBetti.pull k b.inv (RelativeBetti.pull k a.inv v))∈_ ↔ _
    erw [RelativeBetti.Local.lattice_pull k c.hom inferInstance,RelativeBetti.Local.lattice_pull k b.inv inferInstance,
      RelativeBetti.Local.lattice_pull k a.inv inferInstance]
    rfl

omit [Smooth X.hom] [Smooth Y.hom] [LocallyOfFiniteType S.hom] in
theorem comp (i:X⟶Y):points (i≫g)=(points g).comp (points i):=by
  ext x : 1
  exact congrFun (Schemes.along_comp i g) x

end d65pull

end
end SharpPeriods.BoundaryRestriction
