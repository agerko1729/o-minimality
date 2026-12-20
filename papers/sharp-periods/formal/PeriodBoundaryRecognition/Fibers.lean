module

public import PeriodBoundaryDeligne.Theorem
public import PeriodBoundaryRestriction.Theorem

@[expose] public section

/-!
# Intrinsic recognition from arbitrary functorial mixed structures
-/

namespace SharpPeriods.BoundaryRecognition

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## The intrinsic two flags on the original ordinary Betti fibers
-/

section d66model

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point affine cut along specMap)
open BoundaryAffine (map site)
open BoundaryAffine.Fiber (Q quot homeo)
open MarkedScheme (Pt)
open DeligneRationalCurves (locus Points)
open BoundaryRelative (Ready Closed intrinsic)
open BoundaryOff (At)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open BoundaryDeligne (Structure Functorial)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]
variable (R)(I:Ideal R)(x:Pt A)
local notation "p" => map A R
local notation "j" => cut I
local notation "M" => Schemes.points p j
local notation "f" => quot R x

abbrev mark:=locus (I.map (f).toRingHom)
abbrev coord:(M).space x≃ₜPt (Q R x):=(homeo R x).symm
abbrev Marks (V:Set (Pt (Q R x))):=∀u:(M).space x,u.val∈range (along j) ↔ coord R I x u∈V
omit [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R] in
theorem marked:Marks R I x (mark R I x):=by
  intro u
  have e:along (specMap f) (coord R I x u)=u.val:=congrArg Subtype.val ((homeo R x).apply_symm_apply u)
  exact (iff_of_eq (congrArg (fun z=>z∈range (along j)) e.symm)).trans
    (BoundaryDeleting.inverse f I (coord R I x u)).symm

def iso' {V:Set (Pt (Q R x))}(h:Marks R I x V):Schemes.actual p j x≅DeligneExcision.pair V:=
  (Schemes.pointIso p j x).trans (DeligneExcision.iso (coord R I x) h)
abbrev iso:=iso' R I x (marked R I x)
abbrev read:=backward 1 (iso R I x)

def part {R:Type}[CommRing R][Algebra ℂ R](V:Set (Points R))(b:Bool)(n:ℤ):BoundaryCanonical.Sub V:=
  if b then DeligneTate.flag (intrinsic V true) n else DeligneTate.weight (intrinsic V false) n
def value (b:Bool)(n:ℤ):Submodule ℂ (Fiber p j 1 x):=
  (part (mark R I x) b n).map (read R I x).toLinearMap

omit [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R] in
theorem replace {V:Set (Pt (Q R x))}(h:Marks R I x V)(q:V=mark R I x)(b:Bool)(n:ℤ):
    value R I x b n=(part V b n).map (backward 1 (iso' R I x h)).toLinearMap:=by subst V;rfl

def steps (b:Bool)(n:ℤ):Field p j 1:=fun z=>value R I z b n

end d66model

/-!
## Compatibility with topological and algebraic change of fiber coordinates
-/

section d66inter

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point affine cut along specMap)
open BoundaryAffine (map site)
open BoundaryAffine.Fiber (Q quot homeo)
open MarkedScheme (Pt)
open DeligneRationalCurves (locus Points)
open BoundaryRelative (Ready Closed intrinsic)
open BoundaryOff (At)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open BoundaryDeligne (Structure Functorial)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]
variable {S:Schemes.Space}[Smooth S.hom][CompactSpace S.left](R)(I:Ideal R)(g:S⟶affine A)
    (a:BoundaryDeleting.Stable R g I)(x:Point S)
local notation "p" => map A R
local notation "j" => cut I
local notation "V" => family (BoundaryAffine.p R g) (BoundaryAffine.j R g I)
local notation "H" => site R g I x
local notation "y" => along g x
local notation "t" => chart p j 1 g a
local notation "q" => Link.dual t x

omit [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R][CompactSpace S.left] in
theorem aligned : Marks R I y (H).marking:=by
  rw [BoundaryIntrinsic.marking]
  exact marked R I y

def normal:=iso' R I y (aligned R I g x)
local notation "B" => normal R I g x
local notation "z" => Schemes.pointIso p j y
local notation "u" => Schemes.pointIso (BoundaryAffine.p R g) (BoundaryAffine.j R g I) x


omit [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R][CompactSpace S.left] in
theorem square:(u).hom≫((Schemes.geometric p j g).iso x).hom≫(z).inv≫(B).hom=(H).iso.hom:=by
  change _≫_≫_≫(z).hom≫_=(u).hom≫_
  erw [Iso.inv_hom_id_assoc]
  congr 1

open Cycles
private theorem allPull {W X Y Z U:TopPair.{0}}(a:W⟶X)(b:X⟶Y)(c:Y⟶Z)(d:Z⟶U)(r:W⟶U)
    (h:a≫b≫c≫d=r)(w:Cohomology U 1):
    RelativeBetti.pull 1 r w=RelativeBetti.pull 1 a (RelativeBetti.pull 1 b (RelativeBetti.pull 1 c (RelativeBetti.pull 1 d w))):=by
  rw [←h,BettiModel.compound,BettiModel.compound,BettiModel.compound]

theorem inter (w:BoundaryCanonical.Vec (H).marking):(q) ((H).compare w)=backward 1 B w:=by
  apply (q).eq_symm_apply.mp
  exact allPull _ _ _ _ _ (square R I g x) w

theorem identifies (b:Bool)(k:ℤ):(t).copy (steps R I b k) x=
    (part (H).marking b k).map (H).compare.toLinearMap:=by
  change (value R I y b k).comap (q).toLinearMap=_
  rw [replace R I y (aligned R I g x) (BoundaryIntrinsic.marking R g I x)]
  ext f
  constructor
  · rintro ⟨w,hw,he⟩
    exact ⟨w,hw,(q).injective ((inter R I g a x w).trans he)⟩
  rintro ⟨w,hw,rfl⟩
  exact ⟨w,hw,(inter R I g a x w).symm⟩

theorem recorded (U:BoundaryDeleting.System R g I a)(h:BoundaryIntrinsic.Canonical R g I a U):
    (t).Records (steps R I false) (steps R I true) U x:=by
  obtain ⟨r,hr⟩:=h x
  intro k
  rw [identifies,identifies]
  have e:BoundaryIndex.centers U=MarkedWeights.centers:=by
    funext i;fin_cases i <;> rfl
  unfold Wt
  rw [e]
  exact hr k

end d66inter

/-!
## Intrinsic recognition from arbitrary functorial mixed structures
-/

section d66rep

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point affine cut along specMap)
open BoundaryAffine (map site)
open BoundaryAffine.Fiber (Q quot homeo)
open MarkedScheme (Pt)
open DeligneRationalCurves (locus Points)
open BoundaryRelative (Ready Closed intrinsic)
open BoundaryOff (At)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open BoundaryDeligne (Structure Functorial)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]
variable {S:Schemes.Space}[Smooth S.hom](R)(I:Ideal R)(g:S⟶affine A)
  {P:Pair S}(J:Link (map A R) (cut I) 1 P (points g))
  {l:ℕ}{a:ℕ→ℤ}(T:System P l a)(x:Point S)
local notation "y" => along g x

def Reproduces (s:Structure (mark R I y)):Prop:=∀k:ℤ,
  Wt T k x=((s.W k).map (read R I y).toLinearMap).comap (J.dual x).toLinearMap ∧
  T.G k x=((s.F k).map (read R I y).toLinearMap).comap (J.dual x).toLinearMap

def Recognizes:Prop:=At A R I y ∧
  ∃s:Structure (mark R I y),Functorial s ∧ Reproduces R I g J T x s

theorem read_iff:Recognizes R I g J T x ↔ At A R I y ∧
    J.Records (steps R I false) (steps R I true) T x:=by
  apply and_congr_right
  intro e
  let t:=I.map (quot R y).toRingHom
  let v:=BoundaryDeligne.ready t e
  constructor
  · rintro ⟨s,hs,hg⟩
    have h:=BoundaryDeligne.identifies (show Closed (mark R I y) from ⟨t,rfl⟩) s hs v
    rw [h] at hg
    exact hg
  exact fun z=>⟨v.mixed,BoundaryDeligne.existence t e,z⟩

end d66rep

end
end SharpPeriods.BoundaryRecognition
