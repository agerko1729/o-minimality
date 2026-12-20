module

public import PeriodBoundaryCanonical.Probes

@[expose] public section

/-!
# Canonical filtrations for any algebraic normalization of a reducible curve
-/

namespace SharpPeriods.BoundaryCanonical

open Set Function Filter Topology CategoryTheory RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## An algebraic normalization of a finite union of affine curves
-/

section d52cover

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points move Valid)
open DeligneLineBetti (atPoint distinct)
open Schemes (specMap affine along)
open Cycles.Transport (pair ofMap)
open DeligneNormalizedLine (homeomorph)
open DeligneKummer (Poles Marks)
variable {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
  {V D L:Set (Points R)}{U:Set (Points S)}

open BoundaryDisjoint (Pieces)
variable {ι X:Type}[TopologicalSpace ι][DiscreteTopology ι][Fintype ι][TopologicalSpace X]
  [T1Space X](C:ι→Probe R)
structure Cover (D:Set (Points R))(X:Type)[TopologicalSpace X] where
  part:Set X
  t:Pieces part (fun i=>(C i).marks)
  f:C(X,Points R)
  comm:∀i x,f (t.incl i x)=(C i).image x
  proper:IsProperMap f
  onto:Surjective f
  outside:DeligneExcision.UniqueAway f D
  eqn:part=f ⁻¹' D
  factors:Factors C

namespace Cover
variable {C}(q:Cover C D X)
include q

omit [DiscreteTopology ι][Fintype ι][T1Space X] in
theorem complete (i:ι):(C i).Complete D:=by
  apply Set.ext
  intro x
  rw [←q.t.marks i,show (q.t.incl i x)∈q.part ↔ (q.t.incl i x)∈q.f ⁻¹' D from Set.ext_iff.mp q.eqn _]
  exact congrArg (fun x=>x∈D) (q.comm i x) |>.to_iff

omit [DiscreteTopology ι][T1Space X] in
theorem finite:q.part.Finite:=by
  have h (i):(C i).marks.Finite:=(by rw [Probe.marks,←(distinct (C i).M).range]; exact finite_range _)
  apply (finite_iUnion fun i=>(h i).image (q.t.incl i)).subset
  intro x hx
  exact mem_iUnion_of_mem (q.t.tag x) ⟨_,q.t.sends _ hx,q.t.right x⟩

omit [DiscreteTopology ι][T1Space X] in
theorem finite_marking:D.Finite:=by
  rw [←q.onto.image_preimage D,←q.eqn]
  exact q.finite.image _

abbrev arrow:pair q.part⟶pair D:=ofMap q.f q.eqn.le

theorem isIso (n:ℕ):IsIso ((RelativeBetti.integral n).map q.arrow):=by
  have:=BaseChange.affine_t2 R
  have:Finite ↥(q.f ⁻¹' D):=(q.eqn ▸ q.finite).to_subtype
  have hx:=q.t.deforms (fun i=>BoundaryPinching.deforms (distinct (C i).M)
    (by rw [Probe.marks,←(distinct (C i).M).range]; exact finite_range _))
  have hy:=BoundaryPinching.deformation q.f q.proper q.onto q.outside (q.eqn ▸ hx)
  exact DeligneExcision.closed q.f q.proper.isClosedMap q.outside q.finite_marking.isClosed hy hx q.eqn q.eqn.le n

abbrev compare:=(DeligneExcision.dual q.arrow 1 (q.isIso 1)).trans (q.t.equiv 1)

theorem evaluates (v:Vec D)(i:ι):q.compare v i=pull 1 ((C i).arrow ((C i).hits (q.complete i))) v:=by
  have e:q.t.j i≫q.arrow=(C i).arrow ((C i).hits (q.complete i)):=by
    apply Cycles.Transport.pair_ext
    ext z
    exact q.comm i z
  exact (BettiModel.compound _ _ _ v).symm.trans (congrArg (fun f=>pull 1 f v) e)

theorem spans:tested D false⊔tested D true=⊤:=by
  apply BoundaryCanonical.spans C q.factors q.complete
  intro u
  obtain ⟨v,hv⟩:=q.compare.surjective u
  exact ⟨v,(funext fun i=>(q.evaluates v i).symm).trans hv⟩
end Cover

end d52cover

/-!
## Refining a finite collection of normalized marked components
-/

section d52grow

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points move Valid)
open DeligneLineBetti (atPoint distinct)
open Schemes (specMap affine along)
open Cycles.Transport (pair ofMap)
open DeligneNormalizedLine (homeomorph)
open DeligneKummer (Poles Marks)
variable {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
  {V D L:Set (Points R)}{U:Set (Points S)}

open BoundaryDisjoint (Pieces)
variable {ι X:Type}[TopologicalSpace ι][DiscreteTopology ι][Fintype ι][TopologicalSpace X]
  [T1Space X](C:ι→Probe R)
variable {C}(q:Cover C D X)
namespace Cover
variable (h:D⊆L)(e:L.Finite)
include q h e
omit [DiscreteTopology ι][T1Space X] in
theorem grows: ∃P:ι→Probe R,Nonempty (Cover P L X):=by
  have k:(q.f ⁻¹' L).Finite:=by
    have hx:InjOn q.f (q.f ⁻¹' (L \ D)):=fun x hx y _ he=>(q.outside (q.f x) hx.2).unique rfl he.symm
    exact ((q.eqn ▸ q.finite).union (e.sdiff.preimage hx)).subset (fun z hz=>by
      rcases em (q.f z∈D) with g|g
      · exact .inl g
      exact .inr ⟨hz,g⟩)
  let M:=fun i=>(C i).image ⁻¹' L
  have sub (i):(C i).marks⊆M i:=fun _ hx=>h ((q.complete i).le hx)
  have sm (i):(M i).Finite:=by
    refine (k.preimage (LeftInverse.injective (q.t.left i)).injOn).subset (fun z hz=>?_ )
    change q.f (q.t.incl i z)∈L
    rw [q.comm];exact hz
  have nh (i):(M i).Nonempty:=⟨_,sub i ((distinct (C i).M).member 0)⟩
  choose m a ha using fun i=>DeligneRationalCurves.listing (C i).P (M i) (sm i) (nh i)
  let P:ι→Probe R:=fun i=>⟨⟨_,m i,(C i).P,a i⟩,(C i).f⟩
  have b (i):(P i).marks=M i:=ha i
  let t:Pieces (q.f ⁻¹' L) (fun i=>(P i).marks):=
    {q.t with
      marks:=fun i z=>by rw [b];exact congrArg (fun x=>x∈L) (q.comm i z) |>.to_iff
      off:=fun i z hz=>by rw [b];exact sub i (q.t.off i z hz)}
  exact ⟨P,⟨⟨_,t,q.f,q.comm,q.proper,q.onto,fun x hx=>q.outside x (mt (fun hz=>h hz) hx),rfl,q.factors⟩⟩⟩
end Cover

end d52grow

/-!
## Auxiliary endpoint differences vanish on the absolute loops of all probes
-/

section d52kern

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points move Valid)
open DeligneLineBetti (atPoint distinct)
open Schemes (specMap affine along)
open Cycles.Transport (pair ofMap)
open DeligneNormalizedLine (homeomorph)
open DeligneKummer (Poles Marks)
variable {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
  {V D L:Set (Points R)}{U:Set (Points S)}
variable (h:V⊆D)

theorem kernel : (forget h).ker≤tested D false:=by
  rintro a ha
  apply tests.mpr
  intro P t
  apply (DeligneLineHodge.loops (distinct P.M) _).mpr
  intro p hp
  let α:=P.arrow t
  let β:=DeligneFiniteMarks.arrow h
  let r : PathCocycles.Arc (Points R) := PathHomology.image α p
  have hr:r 1=r 0:=congrArg α.hom.right hp
  let v:=PathHomology.path (pair V) ℂ r (Or.inl hr)
  have h₁:=PathHomology.map_path ℂ α p (Or.inl hp)
  have h₂:=PathHomology.map_path ℂ β r (Or.inl hr)
  change a (PathHomology.push ℂ α _)=0
  refine (congrArg a h₁).trans ((congrArg a h₂).symm.trans ?_)
  change forget h a v=0
  rw [show forget h a=0 from ha]
  rfl

end d52kern

/-!
## Canonical filtrations for any algebraic normalization of a reducible curve
-/

section d52comp

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points move Valid)
open DeligneLineBetti (atPoint distinct)
open Schemes (specMap affine along)
open Cycles.Transport (pair ofMap)
open DeligneNormalizedLine (homeomorph)
open DeligneKummer (Poles Marks)
variable {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
  {V D L:Set (Points R)}{U:Set (Points S)}

open BoundaryDisjoint (Pieces)
variable {ι X:Type}[TopologicalSpace ι][DiscreteTopology ι][Fintype ι][TopologicalSpace X]
  [T1Space X](C:ι→Probe R)

variable {C}(q:Cover C D X)
namespace Cover
variable (h:V⊆D)
include q h

omit h in
theorem tested_compl:IsCompl (tested D false) (tested D true):=by
  refine ⟨Submodule.disjoint_def.mpr (fun x hx hy=>?_ ),codisjoint_iff.mpr q.spans⟩
  apply q.compare.injective
  rw [map_zero]
  funext i
  rw [q.evaluates]
  exact Submodule.disjoint_def.mp (C i).compl.disjoint _ (tests.mp hx _ _) (tests.mp hy _ _)

theorem both:IsCompl (contribution h false) (contribution h true):=by
  have:=BaseChange.affine_t2 R
  have:=q.finite_marking.to_subtype
  have:=(q.finite_marking.subset h).to_subtype
  exact DeligneRationalCurves.complementary _ (DeligneFiniteMarks.surjective h) q.tested_compl (kernel h)

theorem formula (b:Bool):intrinsic V b=contribution h b:=by
  refine determined h q.finite_marking (q.both h).disjoint (fun L h' e=>?_ ) b
  obtain ⟨P,⟨t⟩⟩:=q.grows h' e
  exact t.spans

theorem complementary:IsCompl (intrinsic V false) (intrinsic V true):=by
  rw [q.formula h,q.formula h]
  exact q.both h
end Cover

end d52comp

end
end SharpPeriods.BoundaryCanonical
