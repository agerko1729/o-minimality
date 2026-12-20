module

public import PeriodBoundaryDeleting.Immersion
public import PeriodBoundaryUnion.Theorem

@[expose] public section

/-!
# Integral comparison across a closed embedding covering the unmarked locus
-/

namespace SharpPeriods.BoundaryRelative

open Set Function Filter Topology CategoryTheory RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Functorial line tests for infinite relative subsets
-/

section d61gen

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points move Valid)
open DeligneLineBetti (atPoint distinct)
open Schemes (specMap affine along)
open Cycles.Transport (pair ofMap)
open DeligneNormalizedLine (homeomorph)
open DeligneKummer (Poles Marks)
variable {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
  {V D L:Set (Points R)}{U:Set (Points S)}
open BoundaryCanonical (Sub Vec Probe tests tested forget contribution pulls)
/-- Enlarge a possibly infinite relative subset by finitely many
points. A class must lift to a class passing every line probe for
every such enlargement. -/
def intrinsic (V:Set (Points R))(b:Bool):BoundaryCanonical.Sub V:=
  ⨅(D:Set (Points R))(_: (D\V).Finite)(h:V⊆D),contribution h b

theorem check {v:Vec V}{b:Bool}:v∈intrinsic V b ↔
    ∀(D:Set (Points R))(_: (D\V).Finite)(h:V⊆D),v∈contribution h b:=by
  simp only [intrinsic,Submodule.mem_iInf]

theorem finite (t:V.Finite)(b:Bool):intrinsic V b=BoundaryCanonical.intrinsic V b:=by
  ext v
  rw [check,BoundaryCanonical.check]
  refine ⟨fun h D d=>h D (d.subset sdiff_subset),fun h D d=>h D ?_⟩
  exact (d.union t).subset (fun x hx=>if a:x∈V then .inr a else .inl ⟨hx,a⟩)

variable (p:R→ₐ[ℂ]S)
theorem natural (h:Valid p U V)(b:Bool):
    intrinsic V b≤(intrinsic U b).comap (pull 1 (move p h)):=by
  intro v hv
  refine check.mpr (fun K hk u=>?_ )
  let L:=V∪(along (specMap p) '' K)
  have hl:V⊆L:=subset_union_left
  have ho:Valid p K L:=fun x hx=>.inr ⟨x,hx,rfl⟩
  have hL:(L\V).Finite:=by
    apply (hk.image (along (specMap p))).subset
    rintro y ⟨hy,hn⟩
    obtain ⟨x,hx,rfl⟩:=hy.resolve_left hn
    exact ⟨x,⟨hx,mt (h (x:=x)) hn⟩,rfl⟩
  obtain ⟨z,hz,rfl⟩:=check.mp hv L hL hl
  refine ⟨pull 1 (move p ho) z,pulls p ho b hz,?_⟩
  have eqn:DeligneFiniteMarks.arrow u≫move p ho=move p h≫DeligneFiniteMarks.arrow hl:=by ext <;>rfl
  exact (BettiModel.compound _ _ _ z).symm.trans
    ((congrArg (fun f=>pull 1 f z) eqn).trans (BettiModel.compound _ _ _ z))

end d61gen

/-!
## Mixed Tate structures for arbitrary closed markings
-/

section d61ready

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points move Valid)
open DeligneLineBetti (atPoint distinct)
open Schemes (specMap affine along)
open Cycles.Transport (pair ofMap)
open DeligneNormalizedLine (homeomorph)
open DeligneKummer (Poles Marks)
variable {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
  {V D L:Set (Points R)}{U:Set (Points S)}
open BoundaryCanonical (Sub Vec Probe tests tested forget contribution pulls)
structure Ready (V:Set (Points R)):Prop where
  full:Hodge.Full (lattice (pair V) 1)
  rational:RationalHodge.Rational (lattice (pair V) 1) (intrinsic V false)
  compl:IsCompl (intrinsic V false) (intrinsic V true)

open DeligneTate (mixed extension weight flag)
theorem ready (r:BoundaryCanonical.Ready V):Ready V:=by
  refine ⟨r.full,?_,?_⟩
  · rw [finite r.finite];exact r.rational
  rw [finite r.finite,finite r.finite]
  exact r.compl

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
    (natural p e false) (natural p e true)
end Ready

theorem agrees (h:BoundaryCanonical.Ready V): (ready h).mixed=h.mixed:=by
  unfold Ready.mixed BoundaryCanonical.Ready.mixed
  simp only [finite h.finite]

end d61ready

/-!
## Algebraic closed subsets and their finite enlargements
-/

section d61closed

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points move Valid)
open DeligneLineBetti (atPoint distinct)
open Schemes (specMap affine along)
open Cycles.Transport (pair ofMap)
open DeligneNormalizedLine (homeomorph)
open DeligneKummer (Poles Marks)
variable {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
  {V D L:Set (Points R)}{U:Set (Points S)}
open BoundaryCanonical (Sub Vec Probe tests tested forget contribution pulls)
open DeligneRationalCurves (locus)
open Schemes (cut)
open DeligneNormalization (cut_iff)
open AlgebraicGeometry
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
def Closed (V:Set (Points R)):=∃v:Ideal R,locus v=V
namespace Closed
theorem larger (h:Closed V)(e:V⊆D)(t:(D\V).Finite):Closed D:=by
  obtain ⟨I,rfl⟩:=h
  obtain ⟨J,j⟩:=DeligneRationalCurves.closed t
  refine ⟨I⊓J,?_⟩
  have eqn:locus (I⊓J)=locus I∪locus J:=by
    ext z
    obtain ⟨v,rfl⟩:=(Schemes.affineHomeo _).surjective z
    change specMap v∈DeligneModification.mark (cut (I⊓J)) ↔ specMap v∈DeligneModification.mark (cut I) ∨ specMap v∈DeligneModification.mark (cut J)
    rw [cut_iff,cut_iff,cut_iff]
    exact (RingHom.ker_isPrime v.toRingHom).inf_le
  rw [eqn,j,union_sdiff_cancel e]

theorem preimage (h:Closed V)(p:R→ₐ[ℂ]S):Closed (along (specMap p) ⁻¹' V):=by
  obtain ⟨I,rfl⟩:=h
  exact ⟨I.map p.toRingHom,Set.ext fun x=>BoundaryDeleting.inverse _ _ x⟩

theorem closed (h:Closed V):IsClosed V:=by
  obtain ⟨I,rfl⟩:=h
  exact (Schemes.closed_embedding (cut I)).isClosed_range

variable [Algebra.FiniteType ℂ R]
open RelativeBetti.BaseChange
theorem deforms (h:Closed V):Hyperdescent.Deforms V:=by
  obtain ⟨J,rfl⟩:=h
  let _:=DeligneModification.hausdorff (affine R)
  let i:=cut J
  let _:=IntegralChains.of_closed i
  let _:=IntegralChains.compact i
  exact DeligneModification.retract (Marked.deforms (fun C=>Padding.image_valid C i)
    (fun C=>Padding.image_valid C i) (Schemes.closed_embedding i).isClosed_range)

theorem full (h:Closed V):Hodge.Full (lattice (pair V) 1):=by
  obtain ⟨I,rfl⟩:=h
  have:=IntegralChains.finite_closed (Schemes.cut I) 1
  exact RelativeBetti.full _ _
end Closed

end d61closed

/-!
## Integral comparison across a closed embedding covering the unmarked locus
-/

section d61peel

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points move Valid)
open DeligneLineBetti (atPoint distinct)
open Schemes (specMap affine along)
open Cycles.Transport (pair ofMap)
open DeligneNormalizedLine (homeomorph)
open DeligneKummer (Poles Marks)
variable {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
  {V D L:Set (Points R)}{U:Set (Points S)}
open BoundaryCanonical (Sub Vec Probe tests tested forget contribution pulls)
open DeligneRationalCurves (locus)
open Schemes (cut)
open DeligneNormalization (cut_iff)
open AlgebraicGeometry
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable (p:R→ₐ[ℂ]S)
local notation "f" => along (specMap p)
structure Peel (U:Set (Points S))(V:Set (Points R)):Prop where
  surj:Surjective p
  locus:U=f ⁻¹' V
  onto:Vᶜ⊆range f
  closed:Closed V

namespace Peel
variable {p}(s:Peel p U V)
include s
theorem immersion:IsClosedImmersion (specMap p).left:=IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom p.toRingHom) s.surj
theorem inj:Injective f:=by have:=s.immersion;exact Schemes.along_inj _
theorem valid:Valid p U V:=s.locus.le
theorem more (h:V⊆D)(t:(D\V).Finite):Peel p (f ⁻¹' D) D:=
  ⟨s.surj,rfl,(compl_subset_compl.mpr h).trans s.onto,s.closed.larger h t⟩

theorem excises [Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ S](k:ℕ):
    IsIso ((integral k).map (move p s.valid)):=by
  have:=s.immersion
  have e:DeligneExcision.UniqueAway (DeligneModification.map (specMap p)) V:=by
    intro y hy
    obtain ⟨x,rfl⟩:=s.onto hy
    exact ⟨x,rfl,fun _ h=>s.inj h⟩
  exact DeligneExcision.closed _ (Schemes.closed_embedding _).isClosedMap e s.closed.closed
    s.closed.deforms (s.locus.symm ▸ (s.closed.preimage p).deforms) s.locus s.valid k
end Peel

end d61peel

end
end SharpPeriods.BoundaryRelative
