module

public import PeriodBoundaryComponents.Excision
public import PeriodBoundaryCurves.Curves
public import PeriodBoundarySum.Theorem

@[expose] public section

/-!
# Integral comparison and admissibility without filtration input
-/

namespace SharpPeriods.BoundaryComponents

open Set Function Filter Topology CategoryTheory RelativeBetti Cycles.Transport

set_option autoImplicit false

noncomputable section

/-!
## Relations among the normalization classes are supported in weight zero
-/

section d51ker

open scoped Classical
open BoundaryPinching (Hom total Graph Arrow Cover)
variable {S X Y ι:Type}[TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y]
  {n m:ι→ℕ}(F:∀i,MarkedMotion.Family S (n i) (m i))

variable [TopologicalSpace ι][DiscreteTopology ι]

variable {B:Family S X}

namespace Labeled
variable {F}(q:Labeled F B)
variable [Finite ι]
theorem kernel (x:S)(i:ι)(u:(union F).V 1 x)(hu:q.field 1 x u=0):
    pull 1 ((j F i).pair x) u∈DeligneLineHodge.W₀ ((F i).distinct x):=by
  obtain ⟨a,rfl⟩:=(q.compare 1 x).surjective u
  change q.field 1 x (q.compare 1 x a)=0 at hu
  rw [q.projects,q.add_eq] at hu
  have e:RelativeBetti.pull 1 (DeligneFiniteMarks.arrow (q.inside x)) a=0 := by
    apply (backward 1 (B.iso x)).injective
    rw [map_zero]
    exact (BettiModel.compound (B.iso x).hom (DeligneFiniteMarks.arrow (q.inside x)) 1 a).symm.trans hu
  refine Eq.mp (congrArg (fun z=>z∈DeligneLineHodge.W₀ ((F i).distinct x))
    (BettiModel.compound ((j F i).pair x) (q.normalize.pair x) 1 a)) ?_
  apply (DeligneLineHodge.loops ((F i).distinct x) _).mpr
  intro p hp
  let α:=(j F i).pair x≫q.normalize.pair x
  let β:=DeligneFiniteMarks.arrow (q.inside x)
  let r : PathCocycles.Arc (B.bundle.space x) := PathHomology.image α p
  have hr:r 1=r 0:=congrArg α.hom.right hp
  let v:=PathHomology.path (B.bundle.fiber x) ℂ r (Or.inl hr)
  have h₁:=PathHomology.map_path ℂ α p (Or.inl hp)
  have h₂:=PathHomology.map_path ℂ β r (Or.inl hr)
  change a (PathHomology.push ℂ α _)=0
  refine (congrArg a h₁).trans ((congrArg a h₂).symm.trans ?_)
  change RelativeBetti.pull 1 β a v=0
  rw [e];rfl
end Labeled

end d51ker

/-!
## An integral joint quotient of the moving component systems
-/

section d51join

open scoped Classical
open BoundaryPinching (Hom total Graph Arrow Cover)
variable {S X Y ι:Type}[TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y]
  {n m:ι→ℕ}(F:∀i,MarkedMotion.Family S (n i) (m i))

variable [TopologicalSpace ι][DiscreteTopology ι]

variable {B:Family S X}

namespace Labeled
variable {F}(q:Labeled F B)

variable [Fintype ι]
abbrev link (k:ℕ)(x:S)(i:ι):=((p F i).push k x).comp (q.cycle k x)
abbrev image (k:ℕ)(x:S)(i:ι):=(q.link k x i).dualMap
abbrev Classes (x:S):=∀i,(F i).space.V 1 x
abbrev send (x:S)(a:Classes (F:=F) x):=∑i,q.image 1 x i (a i)

theorem image_eq (k:ℕ)(x:S)(i:ι)(z:(F i).space.V k x):
    q.image k x i z=q.field k x (pull k ((p F i).pair x) z):=rfl
theorem lattice_map (k:ℕ)(x:S)(i:ι):MapsTo (q.image k x i) (lattice ((F i).space.pair x) k) (lattice (B.pair x) k):=
  fun _ ha=>q.maps k x (integral_pull k ((p F i).pair x) ha)
theorem path (k:ℕ)(i:ι){s t:S}(γ:Path s t){v:B.hom k s}{w:B.hom k t}(h:B.Travels k γ v w):
    (F i).space.Travels k γ (q.link k s i v) (q.link k t i w):=
  (p F i).travels γ k (q.movement k γ h)

theorem total_eq (x:S)(a:Classes (F:=F) x):q.send x a=q.field 1 x ((pieces F x).sum 1 a):=by
  unfold send BoundaryDisjoint.Pieces.sum
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _=>?_)
  rw [image_eq,retracts]
  rfl

theorem onto_all (x:S):Surjective (q.send x):=by
  intro v
  obtain ⟨w,rfl⟩:=q.surjective x v
  let a:Classes (F:=F) x:=(pieces F x).read 1 w
  exact ⟨a,(q.total_eq x a).trans (congrArg _ ((pieces F x).reconstruct 1 w))⟩

theorem lower (x:S)(a:Classes (F:=F) x)(h:q.send x a=0)(i:ι):a i∈DeligneLineHodge.W₀ ((F i).distinct x):=by
  have he:=q.kernel x i _ ((q.total_eq x a).symm.trans h)
  rw [injects] at he
  exact Eq.mp (congrArg (fun z=>z∈DeligneLineHodge.W₀ ((F i).distinct x))
    (congrFun ((pieces F x).recovers 1 a) i)) he
end Labeled

end d51join

/-!
## An admissible geometric system on a family of reducible curves
-/

section d51app

open scoped Classical Schemes AlgebraicGeometry AffineRings
open AlgebraicGeometry
open Schemes (affine Point)
open MarkedScheme (model read Pt)
open BoundaryProjection (Map)
open BoundarySum (Line)
variable {R ι:Type}[CommRing R][Algebra ℂ R][Smooth (affine R).hom]
  [TopologicalSpace ι][DiscreteTopology ι][Fintype ι]
  (L:ι→Line R){X Y:Schemes.Space}(g:X⟶affine R)(i:Y⟶X)

abbrev models:=fun k=>model (L k).M
abbrev Cover:=Labeled (models L) (family g i)
variable [LocallyOfFiniteType X.hom][CompactSpace X.left][IsClosedImmersion i.left](q:Cover L g i)

def pair:GeometricPeriods.Pair (affine R) where
  X:=X
  Y:=Y
  p:=g
  i:=i
  degree:=1
  stable:=q.stable

def map (k:ι):Map (L k).pair (pair L g i q) where
  cycle x := ((BoundaryCurves.reverse (MarkedScheme.comparison (L k).M)).push 1 x).comp (q.link 1 x k)
  along γ _ _ h:= (BoundaryCurves.reverse (MarkedScheme.comparison (L k).M)).travels γ 1 (q.path 1 k γ h)

theorem value (x:Pt R)(k:ι)(v:(models L k).V x):
    (map L g i q k).field x (read (L k).M x v)=q.image 1 x k v:=by
  change q.image 1 x k (pull 1 ((BoundaryCurves.reverse (MarkedScheme.comparison (L k).M)).pair x)
    (read (L k).M x v))=_
  rw [BoundaryCurves.reverse_eq]
  exact congrArg _ ((read (L k).M x).symm_apply_apply v)

theorem input:BoundarySum.Input L (map L g i q) where
  integral k x v hv:=by
    obtain ⟨u,rfl⟩:=(read (L k).M x).surjective v
    rw [value]
    exact q.lattice_map 1 x k ((MarkedScheme.integral (L k).M x u).mp hv)
  onto:=by
    funext x
    refine top_unique (fun v _=>?_ )
    obtain ⟨a,ha⟩:=q.onto_all x v
    rw [←ha]
    apply Submodule.sum_mem
    exact fun k _=>Submodule.mem_iSup_of_mem k ⟨read (L k).M x (a k),Submodule.mem_top,value _ _ _ _ _ _ _⟩
  lower x a ha k:=by
    let u:=fun j=>(read (L j).M x).symm (a j)
    have hk (j):read (L j).M x (u j)=a j:=(read (L j).M x).apply_symm_apply _
    have e:q.send x u=0:=(Finset.sum_congr rfl (fun j _=>(value L g i q x j (u j)).symm.trans
      (congrArg _ (hk j)))).trans ha
    exact ⟨u k,q.lower x u e k,hk k⟩
abbrev system:=(input L g i q).system
theorem admissible {s:ℤ}(D:PerversePeriods.Realization (pair L g i q) s):
    MixedFlags.Accepted (system L g i q) D ∧ BoundaryMixed.Both (system L g i q) D:=
  (input L g i q).tests D

end d51app

/-!
## Integral comparison and admissibility without filtration input
-/

section d51cert

open scoped Classical Schemes AlgebraicGeometry AffineRings
open AlgebraicGeometry
open Schemes (affine Point)
open MarkedScheme (model read Pt)
open BoundaryProjection (Map)
open BoundarySum (Line)
variable {R ι:Type}[CommRing R][Algebra ℂ R][Smooth (affine R).hom]
  [TopologicalSpace ι][DiscreteTopology ι][Fintype ι]
  (L:ι→Line R){X Y:Schemes.Space}(g:X⟶affine R)(i:Y⟶X)

structure Claims:Prop where
  topological:∀(S X ι:Type)[TopologicalSpace S][TopologicalSpace X][TopologicalSpace ι]
    [DiscreteTopology ι][Fintype ι](n m:ι→ℕ)(F:∀k,MarkedMotion.Family S (n k) (m k))
    (B:Family S X)(q:Labeled F B),B.Trivializes ∧ q.markedPair.Trivializes ∧
    (∀x k,IsIso ((RelativeBetti.integral k).map (q.normalize.pair x))) ∧
    (∀x,Surjective (q.send x)) ∧ ∀x a,q.send x a=0 → ∀k,a k∈DeligneLineHodge.W₀ ((F k).distinct x)
  mixed:∀(R ι:Type)[CommRing R][Algebra ℂ R][Smooth (affine R).hom][TopologicalSpace ι]
    [DiscreteTopology ι][Fintype ι](L:ι→Line R)(X Y:Schemes.Space)(g:X⟶affine R)(i:Y⟶X)
    [LocallyOfFiniteType X.hom][CompactSpace X.left][IsClosedImmersion i.left](q:Cover L g i),
    BoundarySum.Input L (map L g i q) ∧ ∀s (D:PerversePeriods.Realization (pair L g i q) s),
      MixedFlags.Accepted (system L g i q) D ∧ BoundaryMixed.Both (system L g i q) D

theorem verified:Claims:=by
  constructor
  · intro S X ι _ _ _ _ _ n m F B q
    exact ⟨q.trivializes,q.augment.trivializes,fun x k=>q.integral x k,q.onto_all,q.lower⟩
  intro R ι _ _ _ _ _ _ L X Y g i _ _ _ q
  exact ⟨input L g i q,fun _ D=>admissible L g i q D⟩

end d51cert

end
end SharpPeriods.BoundaryComponents
