module

public import PeriodBoundaryDimension.Normalization

@[expose] public section

/-!
# Geometric generic dimension and complex scheme fibers
-/

namespace SharpPeriods.BoundaryDimension

open Set Function Filter

set_option autoImplicit false

noncomputable section

/-!
## Specialization of the finite projection to actual scheme fibers
-/

section d83eval

open scoped Classical TensorProduct
open BoundaryAffine (T inc right)
open BoundarySpreading (Base large exists_range tensor unit injects Removes)
variable {A E R:Type}[CommRing A][CommRing R][Field E]
   [Algebra ℂ A][Algebra A E][Algebra A R]{n:ℕ}
local notation "L" => large (id : Base A E→_)
variable [Algebra ℂ E][Algebra ℂ R][IsScalarTower ℂ A E][IsScalarTower ℂ A R]
open scoped Schemes AlgebraicGeometry AffineRings
open CategoryTheory
open Schemes (Point affine along specMap principal)
open MarkedScheme (Pt atPt)
open BoundaryAffine (map)
open BoundaryAffine.Fiber (Q quot)
variable (R)

variable {B:Type}[CommRing B][Algebra ℂ B][Algebra A B][IsScalarTower ℂ A B](z:Pt B)
local notation "x" => along (map A B) z
local notation "K" => Q R x

theorem point:∃k:T A R B→+*K,k.comp (algebraMap B (T A R B))=(algebraMap ℂ K).comp (atPt z).toRingHom ∧
    ∀v,k (right A R B v)=quot R x v:=by
  let p:=CommRingCat.isPushout_tensorProduct A B R
  let f:=CommRingCat.ofHom ((algebraMap ℂ K).comp (atPt z).toRingHom)
  let g:=CommRingCat.ofHom (quot R x).toRingHom
  have comm:CommRingCat.ofHom (algebraMap A B)≫f=CommRingCat.ofHom (algebraMap A R)≫g:=by
    ext a
    change algebraMap ℂ K (atPt z (algebraMap A B a))=quot R x (inc A R a)
    rw [BoundaryAffine.Fiber.constant R x]
    rw [show atPt x=(atPt z).comp (inc A B) from MarkedScheme.along _ _];rfl
  let k: T A R B→+*K:=(p.desc f g comm).hom
  exact ⟨k,RingHom.ext fun b=>ConcreteCategory.congr_hom (p.inl_desc f g comm) b,
    fun b=>ConcreteCategory.congr_hom (p.inr_desc f g comm) b⟩

variable {R}
omit [Algebra ℂ E][IsScalarTower ℂ A E] in
theorem specializes (s:Finset R)(hs:Algebra.adjoin ℂ (s:Set R)=⊤){d:ℕ}{U:Base A E}
    (h:Witness s d U)(z':Pt U.B):Bound (Q R (along (map A U.B) z')) d:=by
  let a:=along (map A U.B) z'
  obtain ⟨m,t,u,v⟩:=h
  obtain ⟨k,e,y⟩:=point (A:=A) R z'
  have b:Bound (Q R a) m:=by
    apply generators ℂ _ (quot R a) Ideal.Quotient.mk_surjective s hs (k ∘ t)
    intro c hc
    rw [←y]
    exact push _ _ e _ _ (v c hc)
  exact b.trans (Nat.cast_le.mpr u)

end d83eval

/-!
## The generic bound holds on a principal open of the actual family
-/

section d83open

open scoped Classical TensorProduct
open BoundaryAffine (T inc right)
open BoundarySpreading (Base large exists_range tensor unit injects Removes)
variable {A E R:Type}[CommRing A][CommRing R][Field E]
   [Algebra ℂ A][Algebra A E][Algebra A R]{n:ℕ}
local notation "L" => large (id : Base A E→_)
variable [Algebra ℂ E][Algebra ℂ R][IsScalarTower ℂ A E][IsScalarTower ℂ A R]
open scoped Schemes AlgebraicGeometry AffineRings
open CategoryTheory
open Schemes (Point affine along specMap principal)
open MarkedScheme (Pt atPt)
open BoundaryAffine (map)
open BoundaryAffine.Fiber (Q quot)
variable (R)
variable [IsDomain A][Algebra (FractionRing A) E][IsScalarTower A (FractionRing A) E]
    [Algebra.IsAlgebraic (FractionRing A) E][Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]

def On (r:A)(d:ℕ):Prop:=∀z:Pt (Localization.Away r),
    topologicalKrullDim (Schemes.fiber (map A R) (along (principal r) z)).left≤d

omit [IsDomain A][Algebra.FiniteType ℂ A] in
theorem equals (x:Pt A):topologicalKrullDim (Schemes.fiber (map A R) x).left=ringKrullDim (Q R x):=by
  let v:=BoundaryFiberHodge.reduction R x
  let t:=v.left.isClosedEmbedding.isEmbedding.toHomeomorphOfSurjective (BoundaryFiberHodge.surjective R x)
  rw [←PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact le_antisymm t.symm.isInducing.topologicalKrullDim_le t.isInducing.topologicalKrullDim_le

theorem opens {d:ℕ}(h:Bound (T A R E) d):∃r:A,r≠0 ∧ ∀s,r∣s → s≠0 → On R s d:=by
  obtain ⟨X,hX⟩:=Algebra.FiniteType.out (R:=ℂ) (A:=R)
  obtain ⟨w,hw⟩:=spread BoundaryGeneric.incl X h
  obtain ⟨r,hr,u⟩:=BoundaryGeneric.packet (A:=A) w
  refine ⟨r,hr,fun s hs ht z=>?_⟩
  obtain ⟨V⟩:=u s hs ht
  have:=V.source
  have:=V.target
  obtain ⟨y,rfl⟩:=BoundaryDescent.onto (specMap V.f) V.cover.onto z
  have t:along (principal s) (along (specMap V.f) y)=along (map A V.U.B) y:=by
    rw [←V.diagram,Schemes.along_comp];rfl
  rw [t,equals]
  exact specializes X hX (hw V.U V.contains V.flat) y

end d83open

/-!
## The geometric dimension is attained in every dense principal open
-/

section d83rev

open scoped Classical TensorProduct
open BoundaryAffine (T inc right)
open BoundarySpreading (Base large exists_range tensor unit injects Removes)
variable {A E R:Type}[CommRing A][CommRing R][Field E]
   [Algebra ℂ A][Algebra A E][Algebra A R]{n:ℕ}
local notation "L" => large (id : Base A E→_)
variable [Algebra ℂ E][Algebra ℂ R][IsScalarTower ℂ A E][IsScalarTower ℂ A R]
open scoped Schemes AlgebraicGeometry AffineRings
open CategoryTheory
open Schemes (Point affine along specMap principal)
open MarkedScheme (Pt atPt)
open BoundaryAffine (map)
open BoundaryAffine.Fiber (Q quot)
variable (R)
variable [IsDomain A][Algebra (FractionRing A) E][IsScalarTower A (FractionRing A) E]
    [Algebra.IsAlgebraic (FractionRing A) E][Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]

theorem reductionDim (D:Type)[CommRing D]:ringKrullDim D=ringKrullDim (BoundarySupport.red D):=by
  let f:=Ideal.Quotient.mk (⊥:Ideal D).radical
  have t (x:PrimeSpectrum D):RingHom.ker f≤x.asIdeal:=by
    rw [Ideal.mk_ker]
    exact (Ideal.radical_mono bot_le).trans x.isPrime.isRadical.radical.le
  let h:PrimeSpectrum D→PrimeSpectrum (BoundarySupport.red D):=fun x=>
    ⟨x.asIdeal.map f,Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (t x)⟩
  have e (x:PrimeSpectrum D):(h x).asIdeal.comap f=x.asIdeal:=by
    change (x.asIdeal.map f).comap f=_
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    exact sup_eq_left.mpr (t x)
  have z:StrictMono h:=by
    intro x y v
    exact lt_of_le_of_ne (show h x≤h y from Ideal.map_mono v.le)
      (fun q=>v.ne (PrimeSpectrum.ext ((e x).symm.trans ((congrArg (fun a=>a.asIdeal.comap f) q).trans (e y)))))
  exact le_antisymm (Order.krullDim_le_of_strictMono h z) (ringKrullDim_le_of_surjective f Ideal.Quotient.mk_surjective)

open BoundaryGeneric (FieldOf)
open BoundaryParameter (reduced)
open BoundaryLefschetz (restrictR)
local notation "F" => FieldOf A

theorem through (s:A)(hs:s≠0)(J:Finset (Ideal R)):
    ∃(z:Pt (Localization.Away s))(a:ℂ≃+*F)(b:Q R (along (principal s) z)≃+*reduced A R F),
      (∀c,b (algebraMap ℂ _ c)=algebraMap F _ (a c)) ∧
        ∀I∈J,(I.map (quot R (along (principal s) z)).toRingHom).map b.toRingHom=I.map (restrictR A R F):=by
  obtain ⟨x,a,b,hb,_,ha,_,hi⟩:=BoundaryLefschetz.closed A R F (BoundaryLefschetz.field A) {s} ∅ ∅ J
  have v:atPt x s≠0:=by
    intro v
    have u:=ha s (Finset.mem_singleton_self s)
    rw [v,map_zero] at u
    exact hs (BoundaryGeneric.incl (E:=F) (u.symm.trans (map_zero _).symm))
  let z:=specMap (Schemes.extend s ⟨atPt x,v⟩)
  have eqn:along (principal s) z=x:=(Schemes.principal_fac s _).trans ((Schemes.affineHomeo A).apply_symm_apply x)
  refine ⟨z,?_⟩
  rw [eqn]
  exact ⟨a,b,hb,hi⟩

theorem attains (s:A)(hs:s≠0):∃z:Pt (Localization.Away s),
    topologicalKrullDim (Schemes.fiber (map A R) (along (principal s) z)).left=ringKrullDim (T A R F):=by
  obtain ⟨z,_,b,_⟩:=through R s hs ∅
  exact ⟨z,(equals R _).trans (b.ringKrullDim.trans (reductionDim _).symm)⟩

theorem iff_open (d:ℕ):Bound (T A R F) d ↔ ∃r:A,r≠0 ∧ On R r d:=by
  constructor
  · intro h
    obtain ⟨r,hr,t⟩:=opens R h
    exact ⟨r,hr,t r dvd_rfl hr⟩
  rintro ⟨r,hr,h⟩
  obtain ⟨z,hz⟩:=attains R r hr
  exact hz.ge.trans (h z)

end d83rev

/-!
## Geometric generic dimension and complex scheme fibers
-/

section d83end

open scoped Classical TensorProduct
open BoundaryAffine (T inc right)
open BoundarySpreading (Base large exists_range tensor unit injects Removes)
variable {A E R:Type}[CommRing A][CommRing R][Field E]
   [Algebra ℂ A][Algebra A E][Algebra A R]{n:ℕ}
local notation "L" => large (id : Base A E→_)
variable [Algebra ℂ E][Algebra ℂ R][IsScalarTower ℂ A E][IsScalarTower ℂ A R]
open scoped Schemes AlgebraicGeometry AffineRings
open CategoryTheory
open Schemes (Point affine along specMap principal)
open MarkedScheme (Pt atPt)
open BoundaryAffine (map)
open BoundaryAffine.Fiber (Q quot)
variable (R)
variable [IsDomain A][Algebra (FractionRing A) E][IsScalarTower A (FractionRing A) E]
    [Algebra.IsAlgebraic (FractionRing A) E][Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]

open BoundaryGeneric (FieldOf)
def Claims:Prop:=∀(A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R][Algebra A R]
    [IsScalarTower ℂ A R][IsDomain A][Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R],
    (∀d,Bound (T A R (FieldOf A)) d ↔ ∃r:A,r≠0 ∧ On R r d) ∧
    (∀s:A,s≠0→∃z:Pt (Localization.Away s),
      topologicalKrullDim (Schemes.fiber (map A R) (along (principal s) z)).left=ringKrullDim (T A R (FieldOf A)))

theorem verified:Claims:=fun _ R _ _ _ _ _ _ _ _ _=>⟨iff_open R,attains R⟩

end d83end

end
end SharpPeriods.BoundaryDimension
