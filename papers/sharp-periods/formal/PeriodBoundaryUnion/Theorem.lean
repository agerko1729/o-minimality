module

public import PeriodBoundaryUnion.Agreement

@[expose] public section

/-!
# A graded-polarizable admissible system on the original base
-/

namespace SharpPeriods.BoundaryUnion

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Descent of the pair and invariance under sheet choices
-/

section d53pair

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (affine Point along specMap)
open BoundaryCanonical (Probe intrinsic)
open DeligneRationalCurves (Points)
open BoundaryRational (Site)
variable {S X Y:Schemes.Space}[Smooth S.hom]{p:X⟶S}{i:Y⟶X}
  {B ι:Type}[CommRing B][Algebra ℂ B][Smooth (affine B).hom]
  [TopologicalSpace ι][DiscreteTopology ι][Fintype ι]{L:ι→BoundarySum.Line B}
  {f:affine B⟶S}
local notation "b" => Schemes.pr₂ p f
local notation "j" => Schemes.pullMap p f i
local notation "F" => BoundaryComponents.models L
local notation "U" => family b j
variable (q:BoundaryComponents.Cover L (Schemes.pr₂ p f) (Schemes.pullMap p f i))(x:Point (affine B))(H:Site p i (along f x))

variable [LocallyOfFiniteType X.hom][CompactSpace X.left][IsClosedImmersion i.left]
variable [AlgebraicGeometry.Etale f.left](hs:Function.Surjective f.left)
local notation "T" => BoundaryComponents.system L b j q
local notation "up" => BoundaryComponents.pair L b j q
open BoundaryRational (level_zero)

omit [LocallyOfFiniteType X.hom][CompactSpace X.left][IsClosedImmersion i.left] in
include q hs in
theorem trivializes:(family p i).Trivializes:=
  BoundaryRational.Products.descend (Schemes.geometric p i f) (BoundaryDescent.onto f hs) (BoundaryCover.local_homeo f) q.trivializes

def pair : GeometricPeriods.Pair S where
  X:=X
  Y:=Y
  p:=p
  i:=i
  degree:=1
  stable:=Local.of_product (trivializes q hs)

def compatible : GeometricComparison.Compatible (pair q hs) up f :=
  MixedInverseImage.matching (pair q hs) f q.stable
theorem integral : MixedInverseImage.Integral (compatible q hs) :=
  fun z=>MixedInverseImage.natural p i 1 f z
variable (K:∀y,Site p i y)
def Covered:=∀x, Nonempty (Model q x (K (along f x)))
variable {K}(h:Covered q K)
include h hs in
omit [LocallyOfFiniteType X.hom][CompactSpace X.left][IsClosedImmersion i.left][AlgebraicGeometry.Etale f.left] in
theorem selection (y:Point S):BoundaryCanonical.Ready (K y).marking:=by
  obtain ⟨z,rfl⟩:=BoundaryDescent.onto f hs y
  exact (h z).some.ready

include h in
theorem invariant : BoundaryDescent.Invariant (compatible q hs) T:=by
  let A:=selection q hs h
  let C:=compatible q hs
  have a (z:Point (affine B))(k:ℤ):=
    (h z).some.canonical (A (along f z)) k
  have b₁ (z:Point (affine B)):BoundaryDescent.push C ((T).W 1) z=W (A (along f z)) 0:=by
    have e:=(a z 0).1
    rw [level_zero] at e
    exact e
  have b₂ (z:Point (affine B))(k:ℤ):BoundaryDescent.push C ((T).G k) z=G (A (along f z)) k:=(a z k).2
  have b₀ (z:Point (affine B)):BoundaryDescent.push C ((T).W 0) z=⊥:=by
    rw [BoundaryDescent.push,show (T).W 0 z=⊥ from (T).graded.first z,Submodule.map_bot]
  have b₃ (z:Point (affine B)):BoundaryDescent.push C ((T).W 2) z=⊤:=by
    rw [BoundaryDescent.push,show (T).W 2 z=⊤ from (T).graded.last z,Submodule.map_top,
      LinearMap.range_eq_top.mpr (MixedInverseImage.base C z).surjective]
  have c (J:HodgeWeights.Flag up)(R:HodgeWeights.Flag (pair q hs))
      (hr:∀z,BoundaryDescent.push C J z=R (along f z)):BoundaryDescent.Constant C J:=by
    intro z v hv
    rw [hr,hr,hv]
  constructor
  · intro k
    fin_cases k
    · exact c _ (fun _=>⊥) b₀
    · exact c _ (fun y=>W (A y) 0) b₁
    exact c _ (fun _=>⊤) b₃
  exact fun k=>c _ (fun y=>G (A y) k) (fun z=>b₂ z k)

end d53pair

/-!
## A graded-polarizable admissible system on the original base
-/

section d53result

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (affine Point along specMap)
open BoundaryCanonical (Probe intrinsic)
open DeligneRationalCurves (Points)
open BoundaryRational (Site)
variable {S X Y:Schemes.Space}[Smooth S.hom]{p:X⟶S}{i:Y⟶X}
  {B ι:Type}[CommRing B][Algebra ℂ B][Smooth (affine B).hom]
  [TopologicalSpace ι][DiscreteTopology ι][Fintype ι]{L:ι→BoundarySum.Line B}
  {f:affine B⟶S}
local notation "b" => Schemes.pr₂ p f
local notation "j" => Schemes.pullMap p f i
local notation "F" => BoundaryComponents.models L
local notation "U" => family b j
variable (q:BoundaryComponents.Cover L (Schemes.pr₂ p f) (Schemes.pullMap p f i))(x:Point (affine B))(H:Site p i (along f x))

variable [LocallyOfFiniteType X.hom][CompactSpace X.left][IsClosedImmersion i.left]
variable [AlgebraicGeometry.Etale f.left](hs:Function.Surjective f.left)
local notation "T" => BoundaryComponents.system L b j q
local notation "up" => BoundaryComponents.pair L b j q
open BoundaryRational (level_zero)
variable [IsProper f.left]{K:∀y,Site p i y}(h:Covered q K)(y:Point S)
local notation "C" => compatible q hs
local notation "R" => pair q hs
open BoundaryMixed (weights Both)
open AdmissibleGraded (level)
open MarkedWeights (centers)

def system:=BoundaryTrace.mixed C T hs (integral q hs).rational (invariant q hs h)

local notation "A" => system q hs h

theorem descent {d s:ℤ}(D:PerversePeriods.Realization R d)(E:PerversePeriods.Realization up s):
    BoundaryTrace.Result C T D E A:= BoundaryTrace.result _ _ _ _ _ _ _ (BoundaryComponents.admissible _ _ _ _ E).1

theorem agrees:BoundaryMaps.Matches C A T:=
  (descent q hs h (PerversePeriods.canonical R 0) (PerversePeriods.canonical up 0)).correspondence

def Canonical (V:BoundaryCanonical.Ready (K y).marking):=∀k:ℤ, level (weights A y) centers k=W V k ∧ (A).G k y=G V k

theorem computes (V:BoundaryCanonical.Ready (K y).marking): Canonical q hs h y V:=by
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
  intrinsic : ∀t:Point S, ∃V:BoundaryCanonical.Ready (K t).marking, Canonical q hs h t V

theorem result:Result q hs h where
  product:=trivializes q hs
  descended _ _ D E:=descent q hs h D E
  admissible _ D:=by
    let E:=PerversePeriods.canonical up 0
    have a:=descent q hs h D E
    exact ⟨a.accepted,a.tests.mpr (BoundaryComponents.admissible _ _ _ _ E).2⟩
  intrinsic _:=⟨selection q hs h _,computes q hs h _ _⟩
def Claims:Prop:=∀{S X Y:Schemes.Space}[Smooth S.hom]
  {p:X⟶S}{i:Y⟶X}{B ι:Type}[CommRing B][Algebra ℂ B][Smooth (affine B).hom]
  [TopologicalSpace ι][DiscreteTopology ι][Fintype ι]{L:ι→BoundarySum.Line B}{f:affine B⟶S}
  (q:BoundaryComponents.Cover L (Schemes.pr₂ p f) (Schemes.pullMap p f i))
  [LocallyOfFiniteType X.hom][CompactSpace X.left][IsClosedImmersion i.left]
  [AlgebraicGeometry.Etale f.left](hs:Function.Surjective f.left)
  [IsProper f.left]{K:∀y,Site p i y}(h:Covered q K),Result q hs h

theorem verified:Claims:=@result

end d53result

end
end SharpPeriods.BoundaryUnion
