module

public import PeriodBoundaryDiagonal.Theorem
public import PeriodBoundaryGenericSystem.Theorem
public import PeriodSaitoCurve.Theorem

@[expose] public section

/-!
# Relative affine rational curves, their admissible systems and their nearby limits
-/

namespace SharpPeriods.BoundaryCurveLimits

open Set Function Filter Topology CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods RelativeBetti DeligneGeometry

set_option autoImplicit false

noncomputable section

/-!
## The intrinsic Hodge shape of relative affine rational curves
-/

section d87short

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open BoundaryDiagonal (Shape)
open BoundaryIndex (Wt)
open Schemes (Point affine along specMap cut fiber fiberMap)
open BoundaryAffine (map)
open BoundaryAffine.Fiber (Q quot)
open BoundaryChartModel (At Model)
open BoundaryCurveSystem (Bound Qualifies structureAt steps Agrees Realizes)
open MarkedScheme (Pt)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed

section
variable {V U:Type}[AddCommGroup V][Module ℂ V][AddCommGroup U][Module ℂ U]
    (W F:ℤ→Submodule ℂ V)
structure Short:Prop extends Shape W F where
  low:W (-1)=⊥
  high:W 2=⊤
variable {W F}{L:Set V}{N:Set U}

theorem Short.comap (h:Short W F)(v:U≃ₗ[ℂ]V):
    Short (fun n=>(W n).comap v.toLinearMap) (fun n=>(F n).comap v.toLinearMap) where
  toShape:=h.toShape.comap v.toLinearMap
  low:=by rw [h.low];simp
  high:=by rw [h.high];simp

theorem Short.of_maps {M:Mixed L}{K:Mixed N}(h:Short M.W M.F)
    (v:U≃ₗ[ℂ]V)(w:K.Maps M v.toLinearMap):Short K.W K.F:=by
  have s:=h.comap v
  have t (p:ℤ):K.W p=(M.W p).comap v.toLinearMap ∧ K.F p=(M.F p).comap v.toLinearMap:=by
    obtain ⟨e,u⟩:=w.identifies v.surjective p
    rw [←e,←u,Submodule.comap_map_eq_of_injective v.injective,Submodule.comap_map_eq_of_injective v.injective]
    exact ⟨rfl,rfl⟩
  rwa [←funext (fun p=>(t p).1),←funext (fun p=>(t p).2)] at s

theorem short [Subsingleton V](M:Mixed L):Short M.W M.F:=
  ⟨⟨fun _ _=>Subsingleton.elim _ _,fun _ _ _=>le_of_eq (Subsingleton.elim _ _)⟩,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
end

variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
    [Algebra A R][IsScalarTower ℂ A R][Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]
variable (R)(I:Ideal R)(x:Pt A)(h:Qualifies R I x)
local notation "p" => map A R
local notation "J" => cut I
local notation "M" => structureAt p J x (And.left h)
local notation "B" => BoundaryFiberHodge.reduced R I x (And.left h)

theorem model (n:ℕ):Short (M n).W (M n).F:=by
  obtain ⟨s,v⟩:=BoundaryPointLocus.single _ h.2
  let f (m:ℕ):=(backward m (BoundaryRecognition.iso R I x)).symm
  match n with
  | 0=>
    rw [BoundaryCurveSystem.trivial]
    exact ⟨BoundaryDiagonal.graded _ (DeligneCurveDegrees.low _),rfl,rfl⟩
  | 1=>
    have k:B 1=s.mixed:=BoundaryCurveHodge.identifies _ _ ⟨_,rfl⟩ s
    have u:Short (B 1).W (B 1).F:=by
      rw [k]
      exact ⟨BoundaryDiagonal.graded _ s.graded,rfl,rfl⟩
    exact u.of_maps (f 1) (BoundaryFiberHodge.morphism R I x h.1 1)
  | m+2=>
    have:=v m
    have:=(f (m+2)).injective.subsingleton
    exact short _

end d87short

/-!
## Hodge–Tate shape on the actual scheme fibers in every cohomological degree
-/

section d87act

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open BoundaryDiagonal (Shape)
open BoundaryIndex (Wt)
open Schemes (Point affine along specMap cut fiber fiberMap)
open BoundaryAffine (map)
open BoundaryAffine.Fiber (Q quot)
open BoundaryChartModel (At Model)
open BoundaryCurveSystem (Bound Qualifies structureAt steps Agrees Realizes)
open MarkedScheme (Pt)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {S X Y:Schemes.Space} (p:X⟶S)(i:Y⟶X)
  [LocallyOfFiniteType S.hom][LocallyOfFiniteType X.hom][CompactSpace X.left]
  [IsAffineHom p.left][IsClosedImmersion i.left]

variable {A:Type}[CommRing A][Algebra ℂ A][Algebra.FiniteType ℂ A]
    (g:affine A⟶S)(N:Model p i g)

include N in
theorem presented (x:Pt A)(y:Point S)(e:along g x=y)(u:At p i y)(n:ℕ):
    Short (structureAt p i y u.1 n).W (structureAt p i y u.1 n).F:=by
  let t:=BoundaryChartModel.qualifies p i g N x (e.symm ▸ u)
  let w:=N.C.lift x y e
  have :IsIso w.left:=inferInstanceAs (IsIso (N.C.lift x y e).left)
  let z:=(Schemes.closed_embedding w).isEmbedding.toHomeomorphOfSurjective (BoundaryAffine.bijective w).surjective
  let q:=DeligneExcision.iso z (N.C.marked x y e)
  have a:N.C.arrow x y e=q.hom:=by
    apply Cycles.Transport.pair_ext
    ext b : 1
    rfl
  have b:=N.C.morphism x y e n u.1 t.1
  rw [a] at b
  exact (model N.R N.I x t n).of_maps (backward n q) b

theorem actual (x:Point S)(u:At p i x)(n:ℕ):
    Short (structureAt p i x u.1 n).W (structureAt p i x u.1 n).F:=by
  obtain ⟨M⟩:=BoundaryChartModel.model p i x
  exact presented p i x M (𝟙 _) x (Category.id_comp x) u n

theorem tate (x:Point S)(u:At p i x)(n:ℕ):DeligneTate.graded (structureAt p i x u.1 n):=
  BoundaryDiagonal.graded_of _ (actual p i x u n).toShape

end d87act

/-!
## Square-zero logarithms for the actual monodromy of a short Tate system
-/

section d87mono

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open BoundaryDiagonal (Shape)
open BoundaryIndex (Wt)
open Schemes (Point affine along specMap cut fiber fiberMap)
open BoundaryAffine (map)
open BoundaryAffine.Fiber (Q quot)
open BoundaryChartModel (At Model)
open BoundaryCurveSystem (Bound Qualifies structureAt steps Agrees Realizes)
open MarkedScheme (Pt)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {S:Schemes.Space}[Smooth S.hom]{P:Pair S}{l:ℕ}{k:ℕ→ℤ}{d:ℤ}
    (T:System P l k)(D:PerversePeriods.Realization P d)(h:Accepted T D)
open AdmissibleBetti (C2 MQ MC rational TQ TC e NC)
open BoundaryMixed (weights)
open AdmissibleGraded (level)

def Bounded:Prop:=∀x,Short (fun n=>Wt T n x) (fun p=>T.G p x)
theorem Bounded.good (t:Bounded T):BoundaryDiagonal.Good T:=fun x=>(t x).toShape

variable {s:Point S}(γ:Path s s)
local notation "W" => weights T
local notation "c" => BoundaryIndex.centers T
def Loop:Prop:=C2 γ W c ∧ MQ γ W c=level (rational W s) c ∧ MC γ W c=level (W s) c ∧
    (NC P γ)^2=0 ∧ (TC P γ ^ e P s-1)^2=0

theorem square (t:Bounded T)(N:Module.End ℂ (MixedComparison.V P s))
    (u:RelativeMonodromy.Relative N (W s) c (level (W s) c)):N^2=0:=by
  have m:level (W s) c 2=⊤:=(t s).high
  have n:level (W s) c (-1)=⊥:=(t s).low
  apply LinearMap.ext
  intro v
  have g:=u.move 2 (show v∈level (W s) c 2 by rw [m];exact Submodule.mem_top)
  have a:=u.move 0 (show N v∈level (W s) c 0 from g)
  have b:level (W s) c (0-2)≤⊥:=(u.monotone (by norm_num : (0:ℤ)-2≤-1)).trans n.le
  exact b a

include h in
theorem monodromy (t:Bounded T)(q:Monodromy.Conclusion P γ):Loop T γ:=by
  obtain ⟨a,b,z⟩:=BoundaryDiagonal.monodromy T h (t.good T) q
  let w:=AdmissibleBetti.result (BoundaryMixed.admissibleWeights T h) q
  have u:=(w.solution _).mpr ⟨a,z.symm⟩
  exact ⟨a,b,z,square T t _ u,square T t _ ((w.complex.difference _).mp u)⟩

end d87mono

/-!
## The canonical direct and intermediate weights and unique nearby mixed Tate limit
-/

section d87lim

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open BoundaryDiagonal (Shape)
open BoundaryIndex (Wt)
open Schemes (Point affine along specMap cut fiber fiberMap)
open BoundaryAffine (map)
open BoundaryAffine.Fiber (Q quot)
open BoundaryChartModel (At Model)
open BoundaryCurveSystem (Bound Qualifies structureAt steps Agrees Realizes)
open MarkedScheme (Pt)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {S:Schemes.Space}[Smooth S.hom]{P:Pair S}{l:ℕ}{k:ℕ→ℤ}{d:ℤ}
    (T:System P l k)(D:PerversePeriods.Realization P d)(h:Accepted T D)
open AdmissibleBetti (C2 MQ MC rational TQ TC e NC)
open BoundaryMixed (weights)
open AdmissibleGraded (level)

open BoundaryTransport (Tube loop)
open BoundaryMixed (Solution)
open RelativeBetti.DiscMonodromy (Near Germ)
open RelativeBetti.Monodromy (upper punctured)
open SaitoCurve (DirectTest ImageTest Open Image)
open SaitoNearby (Gluing)
open scoped Topology CurveTest CurveTest.DiscGerm

def Discs:Prop:=∀(C:Chart D.image.M)(c:ℝ)(G:Tube C.ring c)(Y:Solution D C G.toGerm c)
    {m:ℕ}{hm:0<m}(Q:BoundaryLattice.Chart (BoundaryDisc.ramify Y hm) {0})
    {z:ℂ}(a:Path z (z+1))(ha:upper a){b:ℝ}(g:C(punctured b,Point S)),Near g C.U G.toGerm →
    (∃! L,Open T D h C G.toGerm.germ L) ∧ (∃! L,Image T D h C G.toGerm.germ L) ∧
    (∃! Z,Gluing T D C G Y Q a ha Z) ∧ ∀ Z,KashiwaraDisc.Limit T D C G Y Q a ha Z →
      DeligneTate.graded Z ∧ Z.W=fun n=>Wt T n (KashiwaraDisc.point D C G Y z)

structure Result:Prop where
  shape:Bounded T
  both:Both T D
  direct:DirectTest T D h
  intermediate:ImageTest T D h
  loops:∀(s:Point S)(γ:Path s s),Monodromy.Conclusion P γ → Loop T γ
  discs:Discs T D h

theorem result (u:Bounded T)(t:Both T D):Result T D h:=by
  obtain ⟨w,v⟩:=SaitoCurve.arcs T D h
  refine ⟨u,t,w.mp t,v.mp t,fun _ γ=>monodromy T D h γ u,?_⟩
  intro C c G Y m hm Q z a ha b g hg
  have p:=t b g ⟨_,_,hg⟩
  obtain ⟨d',i'⟩:=SaitoCurve.disc T D h C _ g hg
  obtain ⟨r,s⟩:=BoundaryDiagonal.verified T D h C G Y Q a ha g (u.good T) hg
  refine ⟨d'.mp p,i'.mp p,(SaitoCurve.limit T D h C c G Y Q a ha g hg).mp (d'.mp p),?_⟩
  exact fun Z v'=>⟨s Z v',r.weight Z v'⟩

end d87lim

/-!
## Intrinsic filtration comparison implies the full mixed limit conclusion
-/

section d87link

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open BoundaryDiagonal (Shape)
open BoundaryIndex (Wt)
open Schemes (Point affine along specMap cut fiber fiberMap)
open BoundaryAffine (map)
open BoundaryAffine.Fiber (Q quot)
open BoundaryChartModel (At Model)
open BoundaryCurveSystem (Bound Qualifies structureAt steps Agrees Realizes)
open MarkedScheme (Pt)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {S X Y:Schemes.Space} (p:X⟶S)(i:Y⟶X)
  [LocallyOfFiniteType S.hom][LocallyOfFiniteType X.hom][CompactSpace X.left]
  [IsAffineHom p.left][IsClosedImmersion i.left]

open BoundaryRestriction (Link pair chart Stable)
open RelativeBetti.DiscMonodromy (points)
variable {B:Schemes.Space}[Smooth B.hom]{P:Pair B}{n:ℕ}{a:C(Point B,Point S)}
    (L:Link p i n P a){l:ℕ}{k:ℕ→ℤ}(T:System P l k)

variable {p i}
theorem bounded (v:∀x,At p i (a x))(b:∀x,Agrees L T x):Bounded T:=by
  intro x
  have u:=(actual p i (a x) (v x) n).comap (L.dual x)
  obtain ⟨_,t⟩:=(BoundaryCurveSystem.exact' L T x).mp (b x)
  rwa [←funext (fun m=>(t m).1),←funext (fun m=>(t m).2)] at u

def Realized:Prop:=∃(l:ℕ)(k:ℕ→ℤ)(T:System P l k),(∀x,Agrees L T x) ∧
  ∀d (D:PerversePeriods.Realization P d),∃h:Accepted T D,Result T D h

theorem realizes (v:∀x,At p i (a x))(r:Realizes L):Realized L:=by
  obtain ⟨l,k,U,b,t⟩:=r
  exact ⟨l,k,U,b,fun d D=>⟨(t d D).1,result U D (t d D).1 (bounded L U v b) (t d D).2⟩⟩

/-- The system may already be specified on the whole smooth base. -/
theorem specified {d:ℤ}(D:PerversePeriods.Realization P d)(h:Accepted T D)
  (g:B⟶S)(e:points g=a)(v:∀x,BoundaryGeometricSystem.Recognizes L T x):Result T D h:=
  result _ _ _ (bounded L T (fun x=>(v x).1) (fun x=>⟨(v x).1.1,(v x).2⟩))
    (BoundaryGeometricSystem.dense L T h g e isOpen_univ (fun x _=>v x) dense_univ)

end d87link

/-!
## The common partition and the model-independent geometric generic condition
-/

section d87families

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open BoundaryDiagonal (Shape)
open BoundaryIndex (Wt)
open Schemes (Point affine along specMap cut fiber fiberMap)
open BoundaryAffine (map)
open BoundaryAffine.Fiber (Q quot)
open BoundaryChartModel (At Model)
open BoundaryCurveSystem (Bound Qualifies structureAt steps Agrees Realizes)
open MarkedScheme (Pt)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed

open RelativeBetti.Geometric (Piece Selectable Partition)
open BoundaryGeometricSystem (Family Test)
open BoundaryGenericSystem (Good Geometric)
open BoundaryRestriction (chart pair Stable identity)
open RelativeBetti.DiscMonodromy (points)
open Schemes (principal)
variable {S X Y:Schemes.Space} (p:X⟶S)(i:Y⟶X)
  [LocallyOfFiniteType S.hom][LocallyOfFiniteType X.hom][CompactSpace X.left]
  [IsAffineHom p.left][IsClosedImmersion i.left]

def Conclusion {B:Schemes.Space}[Smooth B.hom][CompactSpace B.left](f:B⟶S):Prop:=
  ∃v:Stable p i f,∀n,Realized (chart p i n f v) ∧ (2≤n→BoundaryDegrees.Trivial (pair p i n f v))

theorem finish {B:Schemes.Space}[Smooth B.hom][CompactSpace B.left](f:B⟶S)
    (h:∀x, At p i (along f x))(b:BoundaryGeometricSystem.Conclusion p i f):Conclusion p i f:=by
  obtain ⟨w,t⟩:=b
  exact ⟨w,fun n=>⟨realizes _ h (t n).1,(t n).2⟩⟩

variable {A:Type}[CommRing A][Algebra ℂ A][Algebra.FiniteType ℂ A][IsDomain A]
    (g:affine A⟶S)(M:Model p i g)

def Generic:Prop:=∃r:A,r≠0 ∧ ∀s,r∣s → s≠0→∃(_:Smooth (affine (Localization.Away s)).hom),
  Good p i g s ∧ Conclusion p i (principal s≫g)

theorem geometric:Geometric A M.R M.I ↔ Generic p i g:=by
  constructor
  · intro h
    obtain ⟨r,hr,b⟩:=BoundaryGenericSystem.of_model p i g M h
    refine ⟨r,hr,fun s hs hz=>?_⟩
    obtain ⟨w,t,u⟩:=b s hs hz
    exact ⟨w,t,finish _ _ _ t u⟩
  rintro ⟨r,hr,t⟩
  obtain ⟨_,z,_⟩:=t r dvd_rfl hr
  exact (BoundaryGenericSystem.test p i g M).mp ⟨r,hr,z⟩

variable {B:Schemes.Space}{ι:Type}[Fintype ι](D:ι→Family B)
def Every (U:Piece B):=∀j,Conclusion (D j).p (D j).i (U.enter≫(D j).g)

variable [LocallyOfFiniteType B.hom][CompactSpace B.left]
  (W:TopologicalSpace.Closeds B.left){H:Set B.left→Prop}
theorem many (h:∀j,Test (D j))(e:Selectable H):
    ∃P:Partition B W,∀U∈P.pieces,Every D U ∧ H U.support:=by
  obtain ⟨P,r⟩:=BoundaryGeometricSystem.many D W h e
  refine ⟨P,fun U t=>⟨fun j=>finish _ _ _ ?_ ((r U t).1 j),(r U t).2⟩⟩
  intro y
  rw [Schemes.along_comp]
  exact h j _

end d87families

/-!
## Relative affine rational curves, their admissible systems and their nearby limits
-/

section d87cert

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open BoundaryDiagonal (Shape)
open BoundaryIndex (Wt)
open Schemes (Point affine along specMap cut fiber fiberMap)
open BoundaryAffine (map)
open BoundaryAffine.Fiber (Q quot)
open BoundaryChartModel (At Model)
open BoundaryCurveSystem (Bound Qualifies structureAt steps Agrees Realizes)
open MarkedScheme (Pt)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed

open RelativeBetti.Geometric (Piece Selectable Partition)
open BoundaryGeometricSystem (Family Test)
open BoundaryGenericSystem (Good Geometric)
open BoundaryRestriction (chart pair Stable identity)
open RelativeBetti.DiscMonodromy (points)
open Schemes (principal)

theorem original {S:Schemes.Space}[Smooth S.hom](P:Pair S)[IsAffineHom P.p.left]
    {l:ℕ}{w:ℕ→ℤ}(T:System P l w){d:ℤ}(D:PerversePeriods.Realization P d)
    (h:Accepted T D)(v:∀x,BoundaryGeometricSystem.Correct P T x):Result T D h:=
  specified (identity P) T D h (𝟙 S) (ContinuousMap.ext fun x=>Category.comp_id x)
    (fun x=>(BoundaryGeometricSystem.direct P T x).mp (v x))

structure Claims:Prop where
  fiber:∀{S X Y:Schemes.Space} (p:X⟶S)(i:Y⟶X)
    [LocallyOfFiniteType S.hom][LocallyOfFiniteType X.hom][CompactSpace X.left]
    [IsAffineHom p.left][IsClosedImmersion i.left]
    (x:Point S)(u:At p i x)(n:ℕ), Short (structureAt p i x u.1 n).W (structureAt p i x u.1 n).F
  generic:∀{S X Y:Schemes.Space} (p:X⟶S)(i:Y⟶X)
    [LocallyOfFiniteType S.hom][LocallyOfFiniteType X.hom][CompactSpace X.left]
    [IsAffineHom p.left][IsClosedImmersion i.left]
    {A:Type}[CommRing A][Algebra ℂ A][Algebra.FiniteType ℂ A][IsDomain A]
    (g:affine A⟶S)(M:Model p i g),Geometric A M.R M.I ↔ Generic p i g
  joint:∀{B:Schemes.Space}{ι:Type}[Fintype ι](D:ι→Family B)
    [LocallyOfFiniteType B.hom][CompactSpace B.left]
    (W:TopologicalSpace.Closeds B.left){H:Set B.left→Prop},
    (∀j,Test (D j)) → Selectable H → ∃P:Partition B W,∀U∈P.pieces,Every D U ∧ H U.support
  given:∀{S:Schemes.Space}[Smooth S.hom](P:Pair S)[IsAffineHom P.p.left]
    {l:ℕ}{w:ℕ→ℤ}(T:System P l w){d:ℤ}(D:PerversePeriods.Realization P d)(h:Accepted T D),
    (∀x,BoundaryGeometricSystem.Correct P T x)→ Result T D h

theorem verified:Claims:=⟨@actual,@geometric,@many,@original⟩

end d87cert

end
end SharpPeriods.BoundaryCurveLimits
