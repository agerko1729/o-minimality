module

public import PeriodBoundaryCanonical.Normalization

@[expose] public section

/-!
# Intrinsic mixed Hodge structures and graded polarizability
-/

namespace SharpPeriods.BoundaryCanonical

open Set Function Filter Topology CategoryTheory RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Projection formula for each normalized component
-/

section d52proj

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

namespace Cover
variable {C}(q:Cover C D X)(h:V⊆D)

abbrev norm:=(DeligneExcision.dual q.arrow 1 (q.isIso 1))
abbrev source (i:ι):=(q.norm.symm.toLinearMap).comp (pull 1 (q.t.d i))
abbrev project (i:ι):=(forget h).comp (q.source i)
theorem reads {b:Bool}{v:Vec D}:v∈tested D b ↔ ∀i,q.compare v i∈(C i).sub b:=by
  rw [compute C q.factors q.complete]
  simp_rw [q.evaluates]

theorem supported (b:Bool)(i:ι):((C i).sub b).map (q.source i)≤tested D b:=by
  rintro _ ⟨z,hz,rfl⟩
  refine q.reads.mpr fun j=>?_
  change pull 1 (q.t.j j) (q.norm (q.norm.symm (pull 1 (q.t.d i) z)))∈_
  rw [LinearEquiv.apply_symm_apply,←BettiModel.compound]
  by_cases e:j=i
  · subst j
    rw [q.t.identity,pull,(Cycles.Transport.singular _).map_id]
    exact hz
  have t:(Cycles.Transport.singular 1).map (q.t.j j≫q.t.d i)=0:=q.t.outside e ℂ 1
  have ht:pull 1 (q.t.j j≫q.t.d i) z=0:=by
    unfold pull
    rw [t]
    exact LinearMap.ext fun _=>map_zero z
  rw [ht]
  exact Submodule.zero_mem _

theorem joined (b:Bool):tested D b=⨆i,((C i).sub b).map (q.source i):=by
  apply le_antisymm _ (iSup_le (q.supported b))
  intro v hv
  have hx:v=∑i,q.source i (q.compare v i):=by
    change v=∑i,q.norm.symm (pull 1 (q.t.d i) (q.t.read 1 (q.norm v) i))
    rw [←map_sum]
    exact (congrArg q.norm.symm (q.t.reconstruct 1 (q.norm v))).trans (q.norm.symm_apply_apply v) |>.symm
  rw [hx]
  exact Submodule.sum_mem _ (fun i _=>Submodule.mem_iSup_of_mem i ⟨_,q.reads.mp hv i,rfl⟩)

theorem projected (b:Bool):intrinsic V b=⨆i,((C i).sub b).map (q.project h i):=by
  rw [q.formula h,contribution,q.joined,Submodule.map_iSup]
  exact iSup_congr fun i=>(Submodule.map_comp _ _ _).symm
end Cover

end d52proj

/-!
## Rational (0,0) classes and the full integral Betti lattice
-/

section d52rat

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

namespace Cover
variable {C}(q:Cover C D X)(h:V⊆D)

set_option maxHeartbeats 800000 in
theorem integral (i:ι):MapsTo (q.project h i) (lattice (C i).object 1) (lattice (pair V) 1):=by
  intro x hx
  have hi:=integral_pull 1 (q.t.d i) hx
  let y:=pull 1 (q.t.d i) x
  suffices q.norm.symm y∈lattice (pair D) 1 from integral_pull 1 (DeligneFiniteMarks.arrow h) this
  apply (DeligneExcision.exact_lattice q.arrow 1 (q.isIso 1) (q.norm.symm y)).mp
  change q.norm (q.norm.symm (pull 1 (q.t.d i) x))∈_
  rw [LinearEquiv.apply_symm_apply]
  exact hi

include q h in
theorem rational:RationalHodge.Rational (lattice (pair V) 1) (intrinsic V false):=by
  rw [q.projected h]
  exact BoundarySum.rational _ _ (fun i=>DeligneRationalCurves.rational _ (q.integral h i)
    (DeligneLineHodge.rational (distinct (C i).M)))

end Cover

variable [Algebra.FiniteType ℂ R]
theorem full (t:V.Finite):Hodge.Full (lattice (pair V) 1):=by
  obtain ⟨I,rfl⟩:=DeligneRationalCurves.closed t
  have:=DeligneNormalization.affine_type R
  have:=DeligneNormalization.cut_closed I
  have:=IntegralChains.finite_closed (Schemes.cut I) 1
  exact RelativeBetti.full _ _

end d52rat

/-!
## Intrinsic mixed Hodge structures and graded polarizability
-/

section d52mix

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

open DeligneTate (mixed extension weight flag)
structure Ready (V:Set (Points R)):Prop where
  finite:V.Finite
  full:Hodge.Full (lattice (pair V) 1)
  rational:RationalHodge.Rational (lattice (pair V) 1) (intrinsic V false)
  compl:IsCompl (intrinsic V false) (intrinsic V true)

variable {C}
theorem Cover.ready [Algebra.FiniteType ℂ R](q:Cover C D X)(h:V⊆D):Ready V:=by
  have t:=q.finite_marking.subset h
  exact ⟨t,full t,q.rational h,q.complementary h⟩

namespace Ready
variable (r:Ready V)(s:Ready U)
def mixed:DeligneGeometry.Mixed (lattice (pair V) 1):=
  DeligneTate.mixed _ _ r.full r.rational r.compl
theorem graded:DeligneTate.graded r.mixed:=
  (DeligneTate.iff_tate _).mpr (extension _ _ r.full r.rational r.compl)
theorem positive (k:ℕ):Nonempty (PureDegeneration.Polarized (r.mixed.gr_full (2*(k:ℤ))) (2*k)
    (r.mixed.grF (2*(k:ℤ)))):=PureDegeneration.diagonal_polarized _ _ k (r.graded.2 k)
theorem maps (p:R→ₐ[ℂ]S)(e:Valid p U V):r.mixed.Maps s.mixed (pull 1 (move p e)):=
  DeligneTate.maps r.full r.rational r.compl s.full s.rational s.compl _
    (fun _ h=>RationalHodge.integral _ (integral_pull _ _ h))
    (natural p r.finite e false) (natural p r.finite e true)
end Ready

end d52mix

end
end SharpPeriods.BoundaryCanonical
