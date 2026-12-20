module

public import PeriodBoundaryCanonical.Theorem
public import PeriodBoundaryComponents.Theorem
public import PeriodBoundaryRational.Theorem

@[expose] public section

/-!
# Comparing the enlarged relative pairs in the two coordinate systems
-/

namespace SharpPeriods.BoundaryUnion

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Factorization of algebraic probes through the normalized components
-/

section d53factor

open scoped Classical
open DeligneNormalization (Normalizes)
open BoundaryCanonical (Probe Factors)
variable {R:Type}[CommRing R][Algebra ℂ R](A:Probe R)
abbrev ideal:=RingHom.ker A.f
abbrev branch:=(Ideal.Quotient.liftₐ (ideal A) A.f (fun _ h=>h))

def Birational:=Normalizes (branch A)

theorem lift (h:Birational A)(B:Probe R)(he:ideal A ≤ ideal B):
    ∃g:A.P.Ring→ₐ[ℂ]B.P.Ring,g.comp A.f=B.f:=by
  let _:=DeligneNormalizedLine.domain B.P
  let _:=DeligneNormalizedLine.normal B.P
  let v:=Ideal.Quotient.liftₐ (ideal A) B.f (fun _ ha=>he ha)
  let E:DeligneRationalCurves.Chart (R ⧸ ideal A):=⟨_,_,branch A,h⟩
  have t (E:DeligneRationalCurves.Chart (R ⧸ ideal A)):∃g:E.P.Ring→ₐ[ℂ]B.P.Ring,g.comp E.f=v:=by
    obtain ⟨I,a,rfl⟩:=E.anchor
    exact a.lift v
  obtain ⟨g,hg⟩:=t E
  exact ⟨g,AlgHom.ext fun z=>DFunLike.congr_fun hg (Ideal.Quotient.mk _ z)⟩

theorem contains {K:Type}[CommRing K]{ι:Type}[Fintype ι](I:ι→Ideal K)(J:Ideal K)
    [J.IsPrime](h:⨅i,I i ≤ J):∃i,I i ≤J:=by
  by_contra! e
  choose u hu hv using fun i=>Set.not_subset.mp (e i)
  have hemi:(∏i,u i)∈J:=h (Ideal.mem_iInf.mpr (fun i=>(I i).mem_of_dvd
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (hu i)))
  obtain ⟨i,_,he⟩:=Ideal.IsPrime.prod_mem_iff.mp hemi
  exact hv i he

theorem factors {ι:Type}[Fintype ι](C:ι→Probe R)(h:∀i,Birational (C i))
    (k:∀v:R,(∀i,(C i).f v=0)→IsNilpotent v):Factors C:=by
  intro B
  have:=DeligneNormalizedLine.domain B.P
  have : (ideal B).IsPrime:=RingHom.ker_isPrime B.f
  have he:⨅i,ideal (C i) ≤ ideal B:=fun v hv=>
    ((k v (Ideal.mem_iInf.mp hv)).map B.f).eq_zero
  obtain ⟨i,hi⟩:=contains _ _ he
  exact ⟨i,lift (C i) (h i) B hi⟩

end d53factor

/-!
## Specialized algebraic normalization on a finite cover
-/

section d53site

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

abbrev down:(U).bundle.space x ≃ₜ Points H.R:=((Schemes.geometric p i f).point x).trans H.h
abbrev poles (a:ι):=DeligneLineHodge.poles (((F) a).distinct x)
abbrev marks (a:ι):=DeligneLineHodge.marks (((F) a).distinct x)
def probe (k:ι)(u:H.R→ₐ[ℂ](poles (L:=L) x k).Ring):Probe H.R:=
  ⟨⟨_,_,_,marks (L:=L) x k⟩,u⟩

structure Model where
  z:∀k,H.R→ₐ[ℂ](poles (L:=L) x k).Ring
  comm:∀(k:ι)(w:BoundaryComponents.line F x k),down (p:=p) (i:=i) (f:=f) x H (q.f x (BoundaryComponents.put F x k w))=specMap ((DeligneLineBetti.atPoint (poles (L:=L) x k) w).comp (z k))
  reduced:∀v:H.R,(∀k,z k v=0)→IsNilpotent v
  birational:∀k,Birational (probe (L:=L) x H k (z k))
  finite:Algebra.FiniteType ℂ H.R

namespace Model
variable {q x H}(Z:Model q x H)
abbrev probes:=fun k=>probe (L:=L) x H k (Z.z k)
abbrev D:=down (p:=p) (i:=i) (f:=f) x H '' q.big x

omit [Smooth (affine B).hom][DiscreteTopology ι][Fintype ι] in
theorem covers (z:(U).bundle.space x):down (p:=p) (i:=i) (f:=f) x H z∈D (q:=q) (H:=H) ↔ z∈q.big x:=
  ⟨fun ⟨_,hu,e⟩=>(down (p:=p) (i:=i) (f:=f) x H).injective e ▸ hu,fun e=>⟨z,e,rfl⟩⟩

def cover:BoundaryCanonical.Cover Z.probes (D (q:=q) (H:=H)) (BoundaryComponents.domain F x) where
  part:=BoundaryComponents.marked F x
  t:=BoundaryComponents.pieces F x
  f:=⟨_,(down x H).continuous.comp (q.normal x).continuous⟩
  comm k u:=(Z.comm k u).trans ((Z.probes k).eval u).symm
  proper:=(down (p:=p) (i:=i) (f:=f) x H).isProperMap.comp (BoundaryPinching.fiber_proper _ q.proper x)
  onto:=(down (p:=p) (i:=i) (f:=f) x H).surjective.comp (q.onto x)
  outside y hy:=by
    obtain ⟨t,rfl⟩:=(down (p:=p) (i:=i) (f:=f) x H).surjective y
    obtain ⟨z,hz,a⟩:=q.outside x t (mt (covers t).mpr hy)
    exact ⟨z,congrArg (down (p:=p) (i:=i) (f:=f) x H) hz,fun w hw=>a w ((down (p:=p) (i:=i) (f:=f) x H).injective hw)⟩
  eqn:=Set.ext fun z=>((q.hits x z).symm.trans (covers _).symm)
  factors:=factors Z.probes Z.birational Z.reduced
end Model

end d53site

/-!
## Comparing the enlarged relative pairs in the two coordinate systems
-/

section d53align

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

namespace Model
variable {q x H}(Z:Model q x H)
open BoundaryRational.Model (lifted transfer transfer_back)
local notation "A" => D (q:=q) (H:=H)
local notation "d" => transfer (p:=p) (i:=i) (f:=f) (x:=x)
local notation "C" => lifted (p:=p) (i:=i) (f:=f) (x:=x)
omit [Smooth (affine B).hom][DiscreteTopology ι][Fintype ι] in
theorem inside:H.marking⊆A:=by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨w,rfl⟩:=((Schemes.geometric p i f).point x).surjective v
  refine ⟨w,q.inside x ?_,rfl⟩
  exact ((Schemes.geometric p i f).relative x w.val w.prop).mpr hv

def large:q.markedPair.pair x≅DeligneExcision.pair A:=
  DeligneExcision.iso (down x H) (fun w=>(covers w).symm)

local notation "I" => inside (q:=q) (H:=H)
local notation "h" => large (q:=q) (H:=H)
omit [Smooth (affine B).hom] in
theorem first:q.normalize.pair x≫(h).hom=Z.cover.arrow:=by ext <;>rfl

omit [Smooth (affine B).hom][DiscreteTopology ι][Fintype ι] in
theorem square:q.addMarks.pair x≫(h).hom=(C).hom≫H.iso.hom≫DeligneFiniteMarks.arrow I:=by
  rw [q.add_eq]
  let r:(U).bundle.fiber x≅(family p i).bundle.fiber (along f x):=(Schemes.geometric p i f).iso x
  let s:(family p i).bundle.fiber (along f x)≅DeligneExcision.pair H.marking:=DeligneExcision.iso H.h H.marked
  change _ = (((U).iso x).hom ≫ r.hom) ≫ ((family p i).iso (along f x)).inv ≫
    ((family p i).iso (along f x)).hom ≫ s.hom ≫ DeligneFiniteMarks.arrow I
  rw [Iso.inv_hom_id_assoc]
  ext <;>rfl

theorem through (u:BoundaryCanonical.Vec A):
    d (q.field 1 x (Z.cover.norm u))=H.compare (BoundaryCanonical.forget I u):=by
  have ha:Z.cover.norm u=q.compare 1 x (backward 1 h u):=by
    change pull 1 Z.cover.arrow u=_
    rw [←Z.first]
    exact BettiModel.compound _ _ _ _
  rw [ha,q.projects]
  have hb:=BettiModel.compound (q.addMarks.pair x) (h).hom 1 u
  rw [square,BettiModel.compound,BettiModel.compound] at hb
  exact (congrArg (d) hb.symm).trans (transfer_back _)
end Model

end d53align

end
end SharpPeriods.BoundaryUnion
