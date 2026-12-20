module

public import PeriodBoundaryRational.Pair

@[expose] public section

/-!
# Relative periods of curves admitting a moving labeled normalization on a finite cover
-/

namespace SharpPeriods.BoundaryRational

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## A canonical admissible filtration after forgetting the labels
-/

section d39system

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along)
open DeligneKummer (Poles Marks)
open DeligneRationalCurves (Chart Points intrinsic)
open BoundaryPinching.Labeled (small)
variable {S X Y:Schemes.Space}[Smooth S.hom]
  (p:X⟶S)(i:Y⟶X)(y:Point S)
variable {B:Type}[CommRing B][Algebra ℂ B][Smooth (affine B).hom]{n m:ℕ}{P:Poles B n}{M:Marks P m}
  {f:affine B⟶S}
variable {p i}
local notation "b" => Schemes.pr₂ p f
local notation "j" => Schemes.pullMap p f i
variable (q:BoundaryCurves.Cover M (Schemes.pr₂ p f) (Schemes.pullMap p f i))(x:Point (affine B))(H:Site p i (along f x))
variable [LocallyOfFiniteType X.hom][CompactSpace X.left][IsClosedImmersion i.left]
variable [AlgebraicGeometry.Etale f.left](hs:Function.Surjective f.left)
local notation "T" => BoundaryCurves.system M b j q
local notation "up" => BoundaryCurves.pair M b j q
variable [IsProper f.left]{L:∀y,Site p i y}(h:Covered q L)
local notation "C" => compatible q hs
local notation "R" => pair q hs
open BoundaryMixed (weights Both)
open AdmissibleGraded (level)
open MarkedWeights (centers)

def system:=BoundaryTrace.mixed C T hs (integral q hs).rational (invariant q hs h)

local notation "A" => system q hs h

theorem descent {d s:ℤ}(D:PerversePeriods.Realization R d)(E:PerversePeriods.Realization up s):
    BoundaryTrace.Result C T D E A:= BoundaryTrace.result _ _ _ _ _ _ _ (BoundaryCurves.admissible _ _ _ _ E).1

theorem agrees:BoundaryMaps.Matches C A T:=
  (descent q hs h (PerversePeriods.canonical R 0) (PerversePeriods.canonical up 0)).correspondence

def Canonical (V:(L y).Data):=∀k:ℤ, level (weights A y) centers k=V.W k ∧ (A).G k y=V.F k

theorem computes (V:(L y).Data): Canonical y q hs h V:=by
  intro k
  obtain ⟨z,rfl⟩:=BoundaryDescent.onto f hs y
  obtain ⟨u,v⟩:=(h z).some.canonical V k
  have a:=agrees q hs h
  refine ⟨?_,(BoundaryDescent.push_eq _ (a.1 k) z).symm.trans v⟩
  have b' (k':Fin 3): ((T).W k' z).map (MixedInverseImage.base C z).toLinearMap=(A).W k' (along f z):=
    BoundaryDescent.push_eq _ (a.2 k') z
  have c:(level (weights T z) centers k).map (MixedInverseImage.base C z).toLinearMap=level (weights A (along f z)) centers k:=by
    simp only [level,Submodule.map_iSup,weights,MixedFlags.betti,b']
  exact c.symm.trans u

structure Result : Prop where
  product : (family p i).Trivializes
  descended : ∀(d s:ℤ)(D:PerversePeriods.Realization R d)(E:PerversePeriods.Realization up s),
    BoundaryTrace.Result C T D E A
  admissible : ∀(d:ℤ)(D:PerversePeriods.Realization R d),MixedFlags.Accepted A D ∧ Both A D
  intrinsic : ∀t:Point S, Nonempty (L t).Data ∧ ∀V:(L t).Data,Canonical t q hs h V

theorem result:Result q hs h where
  product:=trivializes q hs
  descended _ _ D E:=descent q hs h D E
  admissible _ D:=by
    let E:=PerversePeriods.canonical up 0
    have a:=descent q hs h D E
    exact ⟨a.accepted,a.tests.mpr (BoundaryCurves.admissible _ _ _ _ E).2⟩
  intrinsic _:=⟨⟨selection q hs h _⟩,computes _ q hs h⟩

end d39system

/-!
## Relative periods of curves admitting a moving labeled normalization on a finite cover
-/

section d39summary

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along)
open DeligneKummer (Poles Marks)
open DeligneRationalCurves (Chart Points intrinsic)
open BoundaryPinching.Labeled (small)
variable {S X Y:Schemes.Space}[Smooth S.hom]
  (p:X⟶S)(i:Y⟶X)(y:Point S)
def Claims:Prop:=∀{S X Y:Schemes.Space}[Smooth S.hom]
  {p:X⟶S}{i:Y⟶X}{B:Type}[CommRing B][Algebra ℂ B][Smooth (affine B).hom]
  {n m:ℕ}{P:Poles B n}{M:Marks P m}{f:affine B⟶S}
  (q:BoundaryCurves.Cover M (Schemes.pr₂ p f) (Schemes.pullMap p f i))
  [LocallyOfFiniteType X.hom][CompactSpace X.left][IsClosedImmersion i.left]
  [AlgebraicGeometry.Etale f.left](hs:Function.Surjective f.left)
  [IsProper f.left]{L:∀y,Site p i y}(h:Covered q L),Result q hs h

theorem verified:Claims:=@result

end d39summary

end
end SharpPeriods.BoundaryRational
