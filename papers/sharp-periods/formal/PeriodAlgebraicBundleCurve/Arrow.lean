module

public import PeriodAlgebraicBundleLine

@[expose] public section

/-! # Clearing finitely many denominators in a differential form -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCurve

open AlgebraicBundleForms AlgebraicBundleLine
namespace Clear
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (b : R)
abbrev lift (I : Type) := Forms.lift (I := I) f.toLinearMap
theorem smul {I} (a : R) (v : Alt.Space I R) : lift f I (a • v) = f a • lift f I v :=
  Subtype.ext <| funext fun _ => map_mul f _ _
theorem change' {I J} (e : I ≃ J) (v : Alt.Space J R) :
    lift f I (Alt.change e v) = Alt.change e (lift f J v) := rfl
theorem split' {I} (v : Alt.Space (Option I) R) :
    Alt.split (lift f _ v) = (lift f I (Alt.split v).1,lift f I (Alt.split v).2) := rfl

def Ready (I : Type) : Prop :=
  (∀ w : Alt.Space I S, ∃ n : ℕ, ∃ v, lift f I v = (f b)^n • w) ∧
  ∀ v, lift f I v = 0 → ∃ n : ℕ, b^n • v = 0

variable {f b}
theorem Ready.equiv {I J} (h : Ready f b I) (e : I ≃ J) : Ready f b J := by
  constructor
  · intro w
    obtain ⟨n,v,hv⟩ := h.1 (Alt.change e w)
    refine ⟨n,(Alt.change e).symm v,(Alt.change e).injective ?_⟩
    rw [← change',LinearEquiv.apply_symm_apply,hv,map_smul]
  intro v hv
  obtain ⟨n,hn⟩ := h.2 (Alt.change e v) (by rw [change',hv,map_zero])
  exact ⟨n,(Alt.change e).injective (by rw [map_smul,hn,map_zero])⟩

theorem empty (h : Proper.Localized f.toRingHom b) : Ready f b Empty := by
  constructor
  · intro w
    obtain ⟨n,v,hv⟩ := h.lift (Alt.empty w)
    exact ⟨n,Alt.empty.symm v,Alt.empty.injective hv⟩
  intro v hv
  obtain ⟨n,hn⟩ := h.kill _ (congrArg Alt.empty hv)
  exact ⟨n,Alt.empty.injective hn⟩

theorem Ready.next [CharZero K] {I} (h : Ready f b I) : Ready f b (Option I) := by
  constructor
  · intro w
    obtain ⟨m,x,hx⟩ := h.1 (Alt.split w).1
    obtain ⟨n,y,hy⟩ := h.1 (Alt.split w).2
    obtain ⟨v,hv⟩ := Alt.split_surjective (b^n • x,b^m • y)
    refine ⟨m+n,v,Alt.split_injective (Cartan.unit_two K S) ?_⟩
    rw [split',hv,map_smul (Alt.split (I := I) (R := S))]
    apply Prod.ext
    · change lift f _ (b^n • x) = (f b)^(m+n) • (Alt.split w).1
      rw [smul,map_pow,hx,← mul_smul,mul_comm,pow_add]
    change lift f _ (b^m • y) = (f b)^(m+n) • (Alt.split w).2
    rw [smul,map_pow,hy,← mul_smul,pow_add]
  intro v hv
  have hd := congrArg Alt.split hv
  rw [split',map_zero] at hd
  obtain ⟨m,hm⟩ := h.2 _ (congrArg Prod.fst hd)
  obtain ⟨n,hn⟩ := h.2 _ (congrArg Prod.snd hd)
  refine ⟨m+n,Alt.split_injective (Cartan.unit_two K R) ?_⟩
  rw [map_smul,map_zero]
  apply Prod.ext
  · change b^(m+n) • (Alt.split v).1 = 0
    rw [pow_add,mul_comm,mul_smul,hm,smul_zero]
  change b^(m+n) • (Alt.split v).2 = 0
  rw [pow_add,mul_smul,hn,smul_zero]

theorem ready [CharZero K] (h : Proper.Localized f.toRingHom b) (I : Type) [Finite I] : Ready f b I :=
  Finite.induction_empty_option (fun e a => a.equiv e)
    ((empty h).equiv (Equiv.equivOfIsEmpty _ _)) (fun a => a.next) I
end Clear

end SharpPeriods.AlgebraicBundleCurve


end

/-! ## Change of affine sheet preserving a chosen differential frame -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCurve

open AlgebraicBundleLine AlgebraicBundleForms
variable {K R S I : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

structure Arrow (X : Sheet K R I) (Y : Sheet K S I) where
  f : R →ₐ[K] S
  x : ∀ i, Y.frame.x i = f (X.frame.x i)
  d : ∀ i a, (Y.frame.frame i).op (f a) = f ((X.frame.frame i).op a)

namespace Arrow
def away [Fintype I] (X : Sheet K R I) (b : R) : Arrow X (X.away b) :=
  ⟨IsScalarTower.toAlgHom K R _,fun _ => rfl,AlgebraicBundleResidue.Coordinates.extension X.frame _
    (AlgebraicBundleResidue.Coordinates.away R _ b)⟩
def total {X : Sheet K R I} {Y : Sheet K S I} (A : Arrow X Y) :
    Map (Forms.total X.frame) (Forms.total Y.frame) :=
  ⟨Clear.lift A.f I,Forms.chain _ _ _ A.d⟩

variable {X : Sheet K R (Option I)} {Y : Sheet K S (Option I)} (A : Arrow X Y)

def vertical : Map X.complex Y.complex :=
  ⟨Clear.lift A.f I,Forms.chain (Forms.directions X.frame) (Forms.directions Y.frame) _ (fun i => A.d (some i))⟩

theorem poly (p : Polynomial K) : Forms.poly Y.frame p = A.f (Forms.poly X.frame p) := by
  unfold Forms.poly
  rw [A.x,Polynomial.aeval_algHom_apply]
theorem weight (p : Polynomial K) (u : X.complex.E) :
    A.vertical.f ((Forms.weigh X.frame p).f u) = (Forms.weigh Y.frame p).f (A.vertical.f u) := by
  let v : Alt.Space I R := u
  change Clear.lift A.f I (Forms.poly X.frame p • v) = Forms.poly Y.frame p • Clear.lift A.f I v
  rw [Clear.smul,A.poly]

theorem transport (p : Polynomial K) (x : X.complex.H) :
    A.vertical.h (Line.ev X.complex.op p x) = Line.ev Y.complex.op p (A.vertical.h x) := by
  obtain ⟨u,rfl⟩ := X.complex.onto x
  rw [← Forms.weigh_eq,← Forms.weigh_eq,Map.cls,Map.cls,Map.cls,Map.cls]
  exact congrArg _ (Subtype.ext (A.weight _ _))

variable (p : Polynomial K)
local notation "U" => fun n => Forms.weigh X.frame (p^n)
local notation "V" => fun n => Forms.weigh Y.frame (p^n)
variable [CharZero K] [Finite I] (h : Proper.Localized A.f.toRingHom (Forms.poly X.frame p))
include h in
theorem lift (y : Y.complex.E) : ∃ (n : ℕ) (x : X.complex.E), A.vertical.f x = (V n).f y := by
  obtain ⟨n,x,hx⟩ := (Clear.ready h I).1 y
  refine ⟨n,x,?_⟩
  change Clear.lift A.f _ x = Forms.poly Y.frame _ • (show Alt.Space I S from y)
  rw [A.poly,Forms.poly,map_pow,map_pow]
  exact hx

include h in
theorem kill (x : X.complex.E) (hx : A.vertical.f x = 0) : ∃ n : ℕ, (U n).f x = 0 := by
  obtain ⟨n,hn⟩ := (Clear.ready h I).2 _ hx
  refine ⟨n,?_⟩
  change Forms.poly X.frame _ • (show Alt.Space I R from x) = 0
  rw [Forms.poly,map_pow]
  exact hn

include h in
theorem dense (y : Y.complex.H) : ∃ n x, A.vertical.h x = Line.ev Y.complex.op (p^n) y := by
  obtain ⟨w,rfl⟩ := Y.complex.onto y
  obtain ⟨n,x,hx⟩ := A.lift p h w.val
  have he : A.vertical.f (X.complex.d x) = 0 := by
    rw [← A.vertical.chain,hx]
    exact (V n).cycle _ w.property
  obtain ⟨m,hm⟩ := A.kill p h _ he
  let z : X.complex.Z := ⟨(U m).f x,((U m).chain _).trans hm⟩
  refine ⟨m+n,X.complex.cls z,?_⟩
  rw [pow_add,map_mul,Module.End.mul_apply,← Forms.weigh_eq,← Forms.weigh_eq,Map.cls,Map.cls,Map.cls]
  refine congrArg _ (Subtype.ext ?_)
  change A.vertical.f ((U m).f x) = (V m).f ((V n).f w.val)
  rw [A.weight,hx]

include h in
theorem torsion (x : X.complex.H) (he : A.vertical.h x = 0) : ∃ n, Line.ev X.complex.op (p^n) x = 0 := by
  obtain ⟨w,rfl⟩ := X.complex.onto x
  obtain ⟨y,hy⟩ := (Y.complex.exact _).mp he
  obtain ⟨n,v,hv⟩ := A.lift p h y
  change Y.complex.d y = A.vertical.f w.val at hy
  have ht : A.vertical.f ((U n).f w.val-X.complex.d v) = 0 := by
    rw [map_sub,A.weight,← A.vertical.chain,hv,(V n).chain,hy,sub_self]
  obtain ⟨m,hm⟩ := A.kill p h _ ht
  rw [map_sub,sub_eq_zero] at hm
  refine ⟨m+n,?_⟩
  rw [pow_add,map_mul,Module.End.mul_apply,← Forms.weigh_eq,← Forms.weigh_eq,Map.cls,Map.cls]
  exact (X.complex.exact _).mpr ⟨(U m).f v,((U m).chain _).trans hm.symm⟩

end Arrow

end SharpPeriods.AlgebraicBundleCurve


end

/-! ## The same polynomial frame after localization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCurve

open AlgebraicBundleLine
namespace Arrow
variable {K R S I : Type} [Field K] [CharZero K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    [Finite I] {X : Sheet K R (Option I)} {Y : Sheet K S (Option I)} (A : Arrow X Y)
    (B : X.Frame) (p : Polynomial K) (hp : p ≠ 0) (hd : B.p ∣ p)
    (h : Proper.Localized A.f.toRingHom (Forms.poly X.frame p))

omit [CharZero K] [Finite I] in
theorem combine (a) : A.vertical.h (Line.sum X.complex.op B.v a) =
    Line.sum Y.complex.op (A.vertical.h ∘ B.v) a := by
  simp only [Line.sum,map_sum,A.transport,comp_apply]

def frame : Y.Frame where
  rank := B.rank
  v := A.vertical.h ∘ B.v
  p := p
  nz := hp
  independent a ha := by
    rw [← A.combine] at ha
    obtain ⟨n,hn⟩ := A.torsion p h _ ha
    rw [Line.mul_sum] at hn
    exact fun i => (mul_eq_zero.mp (B.independent _ hn i)).resolve_left (pow_ne_zero _ hp)
  full y := by
    obtain ⟨n,x,hx⟩ := A.dense p h y
    obtain ⟨m,a,ha⟩ := B.full x
    obtain ⟨u,hu⟩ := hd
    have he : p^m = u^m * B.p^m := by rw [hu,mul_pow,mul_comm]
    refine ⟨m+n,fun i => u^m*a i,?_⟩
    rw [pow_add,map_mul,Module.End.mul_apply,← hx,← A.transport,he,map_mul,Module.End.mul_apply,
      ha,Line.mul_sum,A.combine]

end Arrow

end SharpPeriods.AlgebraicBundleCurve
