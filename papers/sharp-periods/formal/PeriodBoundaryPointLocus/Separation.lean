module

public import PeriodBoundaryIsolated.Theorem
public import PeriodBoundaryPointBranches.Theorem

@[expose] public section

/-!
# A common open for every marking
-/

namespace SharpPeriods.BoundaryPointLocus

open Set Function Topology CategoryTheory AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## Evaluation on reduced complex fibers of affine algebras
-/

section d71eval

open scoped Classical Schemes AffineRings AlgebraicGeometry
open Schemes (affine specMap along cut)
open MarkedScheme (Pt atPt)
open BoundaryAffine (inc)
open BoundaryAffine.Fiber (Q quot)
open BoundaryRecognition (mark)
open BoundaryPointBranches (Isolated Label ideal add)
open BoundaryBranches (Index)
open DeligneRationalCurves (locus)
open BoundaryRelative (Closed)
open BoundaryIsolated (Extra)
variable (A R E:Type)[CommRing A][CommRing R][Field E][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R][Algebra A E]

abbrev value (x:Pt A)(y:Pt (Q R x)):R→ₐ[ℂ]ℂ:=(atPt y).comp (quot R x)
variable {A}(x:Pt A)
local notation "f" => value A R x
theorem injective:Injective f:=by
  intro y z he
  apply (Schemes.affineHomeo _).symm.injective
  ext v
  obtain ⟨w,rfl⟩:=Ideal.Quotient.mk_surjective v
  exact DFunLike.congr_fun he w

theorem member (I:Ideal R)(y:Pt (Q R x)):y∈mark R I x ↔ I≤RingHom.ker (f y):=by
  have e:=BoundaryDeleting.inverse (quot R x) I y
  have t:along (specMap (quot R x)) y=specMap (f y):=by
    rw [show specMap (f y)=specMap (atPt y)≫specMap (quot R x) from Schemes.spec_comp _ _]
    rw [show specMap (atPt y)=y from (Schemes.affineHomeo _).apply_symm_apply y]
    rfl
  rw [t] at e
  exact e.trans (DeligneNormalization.cut_iff ..)

theorem evaluation (y:Pt (Q R x))(r:R)(u:Polynomial A):
    f y (Polynomial.aeval r u)=(u.map (atPt x).toRingHom).eval (f y r):=by
  have t:(algebraMap ℂ ℂ).comp (atPt x).toRingHom=(f y).toRingHom.comp (algebraMap A R):=by
    ext a
    change atPt x a=atPt y (quot R x (inc A R a))
    rw [BoundaryAffine.Fiber.constant,AlgHom.commutes]
    rfl
  exact Polynomial.map_aeval_eq_aeval_map t u r

theorem join (I J:Ideal R):mark R (I⊓J) x=mark R I x ∪ mark R J x:=by
  ext y
  rw [mem_union,member,member,member]
  exact (RingHom.ker_isPrime (f y)).inf_le

theorem indexed [Fintype (Label A R E)]:mark R (ideal A R E) x=⋃i:Label A R E,mark R i.val.val x:=by
  ext y
  simp only [member,mem_iUnion]
  have:=RingHom.ker_isPrime (f y)
  exact ⟨BoundaryUnion.contains _ _,fun ⟨i,e⟩=>(iInf_le _ i).trans e⟩

end d71eval

/-!
## Polynomials controlling the size and separation of a branch
-/

section d71poly

open scoped Classical Schemes AffineRings AlgebraicGeometry
open Schemes (affine specMap along cut)
open MarkedScheme (Pt atPt)
open BoundaryAffine (inc)
open BoundaryAffine.Fiber (Q quot)
open BoundaryRecognition (mark)
open BoundaryPointBranches (Isolated Label ideal add)
open BoundaryBranches (Index)
open DeligneRationalCurves (locus)
open BoundaryRelative (Closed)
open BoundaryIsolated (Extra)
variable (A R E:Type)[CommRing A][CommRing R][Field E][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R][Algebra A E]
variable [IsDomain A](t:∀v:E,IsAlgebraic A v)(p:Label A R E)
local notation "I" => Subtype.val (Subtype.val p)
local notation "f" => value A R

include t
omit [Algebra ℂ A][Algebra ℂ R][IsScalarTower ℂ A R] in
theorem relation (r:R):∃(u:Polynomial A)(i:ℕ),u.coeff i≠0 ∧ Polynomial.aeval r u∈I ∧ (r∉I→i=0):=by
  obtain ⟨h,he⟩:=p.prop
  by_cases hr:r∈I
  · exact ⟨Polynomial.X,1,by simp,by simpa using hr,fun g=>(g hr).elim⟩
  have v:h r≠0:=by
    intro e
    exact hr (he.le e)
  obtain ⟨u,hu,a⟩:=(t _).exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_iff_ne_zero.mpr v)
  exact ⟨u,0,hu,he.le ((Polynomial.aeval_algHom_apply h r u).symm.trans a),fun _=>rfl⟩

theorem bounded (r:R):∃a:A,a≠0 ∧ ∀x:Pt A,atPt x a≠0 →
    ((fun y=>f x y r) '' mark R I x).Finite ∧ (r∉I→∀y∈mark R I x,f x y r≠0):=by
  obtain ⟨u,i,h,g,z⟩:=relation A R E t p r
  refine ⟨u.coeff i,h,fun x hx=>?_⟩
  let v:=u.map (atPt x).toRingHom
  have e:v.coeff i≠0:=by rw [show v.coeff i=atPt x (u.coeff i) from Polynomial.coeff_map ..];exact hx
  have a':v≠0:=fun he=>e (by rw [he,Polynomial.coeff_zero])
  have q (y:Pt (Q R x))(hy:y∈mark R I x):v.IsRoot (f x y r):=
    (evaluation R x y r u).symm.trans ((member R x I y).mp hy g)
  refine ⟨(Polynomial.finite_setOfPred_isRoot a').subset (image_subset_iff.mpr (fun y hy=>q y hy)),?_⟩
  intro hr y hy hj
  have b:=q y hy
  rw [hj,Polynomial.zero_isRoot_iff_coeff_zero_eq_zero] at b
  rw [z hr] at e
  exact e b

end d71poly

/-!
## Finite and open fibers on one common principal open
-/

section d71unif

open scoped Classical Schemes AffineRings AlgebraicGeometry
open Schemes (affine specMap along cut)
open MarkedScheme (Pt atPt)
open BoundaryAffine (inc)
open BoundaryAffine.Fiber (Q quot)
open BoundaryRecognition (mark)
open BoundaryPointBranches (Isolated Label ideal add)
open BoundaryBranches (Index)
open DeligneRationalCurves (locus)
open BoundaryRelative (Closed)
open BoundaryIsolated (Extra)
variable (A R E:Type)[CommRing A][CommRing R][Field E][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R][Algebra A E]
variable [IsDomain A](t:∀v:E,IsAlgebraic A v)(p:Label A R E)
local notation "IP" => Subtype.val (Subtype.val p)
local notation "f" => value A R

theorem gather {ι:Type}[Fintype ι](D:ι→Pt A→Prop)(s:∀i,∃a:A,a≠0 ∧ ∀x:Pt A,atPt x a≠0→D i x):
    ∃a:A,a≠0 ∧ ∀x:Pt A,atPt x a≠0 → ∀i,D i x:=by
  choose g hg h using s
  refine ⟨∏i,g i,Finset.prod_ne_zero_iff.mpr (fun i _=>hg i),fun x hx i=>h i x ?_⟩
  rw [map_prod] at hx
  exact Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _)

variable [Algebra.FiniteType ℂ R]
include t
theorem finite:∃a:A,a≠0 ∧ ∀x:Pt A,atPt x a≠0→(mark R IP x).Finite:=by
  obtain ⟨u,h⟩:=BoundaryLefschetz.determines R
  let T:=fun (i:u)(x:Pt A)=>(fun y=>f x y i.val) '' mark R IP x
  obtain ⟨a,ha,g⟩:=gather A (fun i x=>(T i x).Finite) (fun i=>by
    obtain ⟨a,h₁,h₂⟩:=bounded A R E t p i.val
    exact ⟨a,h₁,fun x hx=>(h₂ x hx).1⟩)
  refine ⟨a,ha,fun x hx=>?_⟩
  let v:=fun y (i:u)=>f x y i.val
  have e:Injective v:=by
    intro y z hv
    apply injective R x
    have hz:=h ℂ (f x y).toRingHom (f x z).toRingHom
      (fun c=>((f x y).commutes c).trans ((f x z).commutes c).symm)
      (fun c hc=>congrFun hv ⟨c,hc⟩)
    exact AlgHom.ext fun c=>DFunLike.congr_fun hz c
  exact ((Set.Finite.pi (g x hx)).preimage e.injOn).subset (fun y hy _ _=>⟨y,hy,rfl⟩)

theorem opened:∃a:A,a≠0 ∧ ∀x:Pt A,atPt x a≠0→IsOpen (mark R IP x):=by
  have:=Algebra.FiniteType.isNoetherianRing ℂ R
  let _:=(minimalPrimes.finite_of_isNoetherianRing R).fintype
  obtain ⟨r,hr,hg⟩:=BoundaryBranches.separate p.val
  obtain ⟨a,ha,u⟩:=bounded A R E t p r
  refine ⟨a,ha,fun x hx=>?_⟩
  let J:=Ideal.span {r}
  have h:mark R IP x=(mark R J x)ᶜ:=by
    ext y
    rw [mem_compl_iff,member R x J,Ideal.span_singleton_le_iff_mem]
    refine ⟨(u x hx).2 hr y,fun hy=>?_⟩
    have:=RingHom.ker_isPrime (f x y)
    obtain ⟨q,hq,hq'⟩:=Ideal.exists_minimalPrimes_le (I:=(⊥:Ideal R)) (J:=RingHom.ker (f x y)) bot_le
    have eqn:p.val=(⟨q,hq⟩:Index R):=by
      by_contra he;exact hy (hq' (hg ⟨q,hq⟩ he))
    exact (member R x IP y).mpr ((congrArg Subtype.val eqn).le.trans hq')
  rw [h]
  exact (show Closed (mark R J x) from ⟨_,rfl⟩).closed.isOpen_compl

end d71unif

/-!
## A common open for every marking
-/

section d71sep

open scoped Classical Schemes AffineRings AlgebraicGeometry
open Schemes (affine specMap along cut)
open MarkedScheme (Pt atPt)
open BoundaryAffine (inc)
open BoundaryAffine.Fiber (Q quot)
open BoundaryRecognition (mark)
open BoundaryPointBranches (Isolated Label ideal add)
open BoundaryBranches (Index)
open DeligneRationalCurves (locus)
open BoundaryRelative (Closed)
open BoundaryIsolated (Extra)
variable (A R E:Type)[CommRing A][CommRing R][Field E][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R][Algebra A E]
variable [IsDomain A](t:∀v:E,IsAlgebraic A v)(p:Label A R E)
local notation "I" => Subtype.val (Subtype.val p)
local notation "f" => value A R
variable [Algebra.FiniteType ℂ R]
include t
theorem separated:∃a:A,a≠0 ∧ ∀x:Pt A,atPt x a≠0 →
    (mark R (ideal A R E) x).Finite ∧ IsOpen (mark R (ideal A R E) x):=by
  have:=Algebra.FiniteType.isNoetherianRing ℂ R
  let _:=(minimalPrimes.finite_of_isNoetherianRing R).fintype
  obtain ⟨a,ha,wa⟩:=gather A _ (fun p=>finite A R E t p)
  obtain ⟨b,hb,wb⟩:=gather A _ (fun p=>opened A R E t p)
  refine ⟨a*b,mul_ne_zero ha hb,fun x hx=>?_⟩
  rw [indexed]
  rw [map_mul,mul_ne_zero_iff] at hx
  exact ⟨finite_iUnion (wa x hx.1),isOpen_iUnion (wb x hx.2)⟩

theorem extra :∃a:A,a≠0 ∧ ∀x:Pt A,atPt x a≠0 → ∀J:Ideal R,
    Extra (mark R J x) (mark R (add A R E J) x):=by
  obtain ⟨a,ha,h⟩:=separated A R E t
  refine ⟨a,ha,fun x hx J=>?_⟩
  obtain ⟨v,u⟩:=h x hx
  have q:Closed (mark R J x):=⟨_,rfl⟩
  rw [add,join]
  have e:(mark R J x∪mark R (ideal A R E) x)\mark R J x=mark R (ideal A R E) x\mark R J x:=by
    ext z
    exact ⟨fun h'=>⟨Or.resolve_left h'.1 h'.2,h'.2⟩,fun h'=>⟨.inr h'.1,h'.2⟩⟩
  exact ⟨subset_union_left,q.closed,e.symm ▸ v.subset sdiff_subset,e.symm ▸ u.sdiff q.closed⟩

end d71sep

end
end SharpPeriods.BoundaryPointLocus
