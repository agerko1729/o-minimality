module

public import PeriodDeligneCurvePointTests
public import PeriodDeligneIsotrivialPairs

@[expose] public section

/-! # A common stratification for any finite family of admissible systems -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneJointCurveStrata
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
open DeligneCurveTransfer (Ready ascending descending)
open DeligneMultisections (over_generic)

open DeligneCurveMultisections (center Prepared Tests)

open DeligneCurvePointTests (point from_point)
variable {ι:Type}
structure Pair (S:Space) where
  X : Space
  Y : Space
  [finite : LocallyOfFiniteType X.hom]
  [compact : CompactSpace X.left]
  p : X⟶S
  i : Y⟶X
  [closed : IsClosedImmersion i.left]
  [small : SmallFibers p]
attribute [instance] Pair.finite Pair.compact Pair.closed Pair.small
variable (B:ι→Pair S)
def Good:=∀j,Concludes (B j).p (B j).i
def Stage (J:Finset ι) (V:Site S) [Smooth V.space.hom]:=∀j∈J,Ready (B j).p (B j).i V.enter
def Goal (J:Finset ι) (T:Piece S):=
  ∃(V:Site S) (_:Algebra.IsStandardSmooth ℂ V.R) (s:Smooth V.space.hom),
    @Site.piece _ V s=T ∧ Stage B J V
theorem shrink (s:Good B) (J:Finset ι) (V:Site S) :
    ∃T:Piece S,Goal B J T ∧ ∃U,IsOpen U ∧ T.support=U∩V.support := by
  induction J using Finset.induction with
  | empty =>
    obtain ⟨a,d,h⟩:=SpecializationStrata.generic_smooth V.R
    let W:=V.shrink a d
    have c:Algebra.IsStandardSmooth ℂ W.R:=h
    have t:Smooth W.space.hom:=GeometricDirect.affine_smooth
    exact ⟨@Site.piece _ W t,⟨W,c,t,rfl,by simp [Stage]⟩,V.shrink_open a d⟩
  | insert j J _ ih =>
    obtain ⟨_,⟨W,b,t,rfl,r⟩,U,h,e⟩:=ih
    obtain ⟨a,d,c,k,m⟩:=from_point _ _ W (point _ _ (s j) _)
    let R:=W.shrink a d
    obtain ⟨P,hP,eP⟩:=W.shrink_open a d
    change W.support=_ at e
    refine ⟨@Site.piece _ R k,⟨R,c,k,rfl,?_⟩,P∩U,hP.inter h,?_⟩
    · intro i v
      rcases Finset.mem_insert.mp v with rfl|v
      · exact m
      exact ascending _ _ W.enter (principal a) (r i v)
    change R.support=_
    rw [eP,e,inter_assoc]

variable [Fintype ι]
def Together (H:Set S.left→Prop):=
    ∃D:Partition S univ,∀T∈D.pieces,Goal B Finset.univ T ∧ H T.support
theorem joint (s:Good B) {H:Set S.left→Prop} (h:Selectable H) : Together B H:=by
  have a:Generic (Goal B Finset.univ) H:=fun V _=>shrink B s Finset.univ V
  exact a.all h
theorem isotrivial (s:∀j,DeligneIsotrivialPairs.Isotrivial (B j).p) {H:Set S.left→Prop}
    (h:Selectable H) : Together B H :=
  joint B (fun j=>DeligneIsotrivialPairs.unconditional _ _ (s j)) h

def Claims:=∀{S:Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left] {ι:Type} [Fintype ι]
  (B:ι→Pair S),Good B → ∀{H:Set S.left→Prop},Selectable H → Together B H
theorem verified:Claims:=by
  intro _ _ _ _ _ B s H h
  exact joint B s h

end SharpPeriods.DeligneJointCurveStrata
