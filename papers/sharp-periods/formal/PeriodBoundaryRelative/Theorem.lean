module

public import PeriodBoundaryRelative.Probes

@[expose] public section

/-!
# Functorial mixed Hodge structures and exactness for closed modifications
-/

namespace SharpPeriods.BoundaryRelative

open Set Function Filter Topology CategoryTheory RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Every line test factors or dies on the marking
-/

section d61split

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
namespace Peel
variable {p}(s:Peel p U V)
theorem roots {n:ℕ}(P:Poles ℂ n)(v:P.Ring)(h:∀x,atPoint P x v=0):v=0:=by
  by_contra hn
  have he:=DeligneRationalCurves.roots P _ hn
  obtain ⟨w,hw⟩:=((finite_range P.a).union (he.image Subtype.val)).exists_notMem
  have h₁:∀a,w≠P.a a:=fun a t=>hw (.inl ⟨a,t.symm⟩)
  exact hw (.inr ⟨⟨w,h₁⟩,h _,rfl⟩)

include s in
theorem factors (A:Probe R):range A.image⊆V ∨
    ∃g:S→ₐ[ℂ]A.P.Ring,g.comp p=A.f:=by
  obtain ⟨I,hi⟩:=s.closed
  by_cases ha:I≤RingHom.ker A.f.toRingHom
  · left
    rintro _ ⟨z,rfl⟩
    rw [A.eval,←hi]
    refine (cut_iff ..).mpr (fun v hv=>?_ )
    change atPoint A.P z (A.f v)=0
    rw [show A.f v=0 from ha hv,map_zero]
  right
  obtain ⟨u,hu,ht⟩:=Set.not_subset.mp ha
  have:=DeligneNormalizedLine.domain A.P
  have he:RingHom.ker p.toRingHom≤RingHom.ker A.f.toRingHom:=by
    intro v hv
    have e:A.f u*A.f v=0:=by
      apply roots
      intro x
      rw [map_mul,mul_eq_zero]
      by_cases h:A.image x∈V
      · rw [←hi,A.eval] at h
        exact .inl ((cut_iff ..).mp h hu)
      obtain ⟨y,hy⟩:=s.onto h
      obtain ⟨w,rfl⟩:=(Schemes.affineHomeo _).surjective y
      change specMap w≫specMap p=_ at hy
      rw [←Schemes.spec_comp,A.eval] at hy
      exact .inr ((DFunLike.congr_fun (Schemes.spec_inj hy.symm) v).trans
        (by change w (p v)=0;rw [show p v=0 from hv,map_zero]))
    exact (mul_eq_zero.mp e).resolve_left ht
  exact ⟨_,AlgHom.liftOfSurjective_comp p s.surj A.f he⟩

theorem pulled (b:Bool):tested V b=(tested U b).comap (pull 1 (move p s.valid)):=by
  refine le_antisymm (pulls p s.valid b) (fun v hv=>tests.mpr (fun A ha=>?_ ))
  rcases s.factors A with h|⟨g,hg⟩
  · have eqn:(Cycles.Transport.singular 1).map (A.arrow ha)=0:=
      BoundaryDisjoint.dies ℂ _ (fun z=>h (mem_range_self z)) 1
    have hz:pull 1 (A.arrow ha) v=0:=by
      unfold pull
      rw [eqn]
      exact LinearMap.ext fun _=>map_zero v
    rw [hz]
    exact Submodule.zero_mem _
  let B:Probe S:=⟨A.toLine,g⟩
  have hc (z:A.X):f (B.image z)=A.image z:=by
    change B.image z≫specMap p=_
    rw [B.eval,←Schemes.spec_comp,A.eval,AlgHom.comp_assoc,hg]
  have ht:B.Hits U:=fun z hz=>s.locus.ge (show f (B.image z)∈V from (hc z).symm ▸ ha hz)
  have eqn:B.arrow ht≫move p s.valid=A.arrow ha:=by
    apply Cycles.Transport.pair_ext
    ext z
    exact hc z
  have he:=tests.mp hv B ht
  have hu:=BettiModel.compound (B.arrow ht) (move p s.valid) 1 v
  rw [eqn] at hu
  exact hu.symm ▸ he
end Peel

end d61split

/-!
## Independence of the surviving presentation
-/

section d61move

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
namespace Peel
variable {p}(s:Peel p U V)
variable [Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ S]
abbrev compare:=DeligneExcision.dual (move p s.valid) 1 (s.excises 1)
local notation "d" => s.compare

theorem equal (b:Bool):intrinsic V b=(intrinsic U b).comap (d).toLinearMap:=by
  refine le_antisymm (natural p s.valid b) (fun v hv=>check.mpr fun D hd h=>?_ )
  let r:=s.more h hd
  let K:=f ⁻¹' D
  have hk:(K\U).Finite:=by
    rw [s.locus]
    change (f ⁻¹' (D\V)).Finite
    exact hd.preimage s.inj.injOn
  have e:U⊆K:=s.locus.le.trans (preimage_mono h)
  obtain ⟨a,ha,he⟩:=check.mp hv K hk e
  let w:=r.compare.symm a
  have h₁:pull 1 (move p r.valid) w=a:=r.compare.apply_symm_apply _
  have h₂:w∈tested D b:=by
    rw [r.pulled]
    change pull 1 (move p r.valid) w∈tested K b
    rw [h₁]
    exact ha
  refine ⟨w,h₂,(d).injective ?_⟩
  have ht:move p s.valid≫DeligneFiniteMarks.arrow h=DeligneFiniteMarks.arrow e≫move p r.valid:=by ext <;>rfl
  change pull 1 (move p s.valid) (pull 1 (DeligneFiniteMarks.arrow h) w)=_
  rw [←BettiModel.compound,ht,BettiModel.compound,h₁]
  exact he

theorem image (b:Bool):intrinsic V b=(intrinsic U b).map (d).symm.toLinearMap:=by
  rw [s.equal,Submodule.comap_equiv_eq_map_symm]

theorem integral:MapsTo (d).symm (lattice (pair U) 1) (lattice (pair V) 1):=by
  intro v hv
  apply (DeligneExcision.exact_lattice _ _ (s.excises 1) _).mp
  change d ((d).symm v)∈_
  rw [LinearEquiv.apply_symm_apply]
  exact hv

include s in
theorem ready (h:Ready U):Ready V:=by
  refine ⟨s.closed.full,?_,?_⟩
  · rw [s.image]
    exact DeligneRationalCurves.rational _ s.integral h.rational
  rw [s.image,s.image]
  exact Submodule.isCompl_map (d).symm h.compl
end Peel

end d61move

/-!
## Functorial mixed Hodge structures and exactness for closed modifications
-/

section d61sum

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
namespace Peel
variable {p}(s:Peel p U V)
variable [Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ S](r:Ready V)(t:Ready U)
open DeligneTate (weight flag)
local notation "d" => s.compare.symm

theorem computes (k:ℤ):
    (t.mixed.W k).map (d).toLinearMap=r.mixed.W k ∧ (t.mixed.F k).map (d).toLinearMap=r.mixed.F k:=by
  change (weight (intrinsic U false) k).map _=weight (intrinsic V false) k ∧
    (flag (intrinsic U true) k).map _=flag (intrinsic V true) k
  constructor
  · unfold weight
    split_ifs
    · exact Submodule.map_bot _
    · exact (s.image false).symm
    rw [Submodule.map_top,LinearMap.range_eq_top.mpr (d).surjective]
  unfold flag
  split_ifs
  · rw [Submodule.map_top,LinearMap.range_eq_top.mpr (d).surjective]
  · exact (s.image true).symm
  exact Submodule.map_bot _
end Peel

structure Claims:Prop where
  natural:∀{R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
    {V:Set (Points R)}{U:Set (Points S)}(p:R→ₐ[ℂ]S)(r:Ready V)(t:Ready U)(h:Valid p U V),
    r.mixed.Maps t.mixed (pull 1 (move p h))
  modifies:∀{R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
    {V:Set (Points R)}{U:Set (Points S)}(p:R→ₐ[ℂ]S)(s:Peel p U V)
    [Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ S](t:Ready U),
    ∃r:Ready V,∀k:ℤ,
    (t.mixed.W k).map s.compare.symm.toLinearMap=r.mixed.W k ∧
    (t.mixed.F k).map s.compare.symm.toLinearMap=r.mixed.F k

theorem verified:Claims:=⟨fun p r t h=>r.maps t p h,fun _ s _ _ t=>⟨s.ready t,s.computes _ t⟩⟩

end d61sum

end
end SharpPeriods.BoundaryRelative
