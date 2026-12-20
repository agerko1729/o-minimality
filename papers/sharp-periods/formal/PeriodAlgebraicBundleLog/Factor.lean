module

public import PeriodAlgebraicBundleLog.Gysin

@[expose] public section

/-! # Factoring a change of sheet through a localization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLog

open AlgebraicBundleLine AlgebraicBundleCurve
namespace Factor
variable {K R S I : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    [Fintype I] {X : Sheet K R I} {Y : Sheet K S I}
def ofCoords (f : R →ₐ[K] S) (h : ∀ i, Y.frame.x i = f (X.frame.x i)) : Arrow X Y where
  f := f
  x := h
  d i a := by
    let V := Spread.Cross.fromTarget f.toRingHom (Y.frame.frame i)
    have hb (b : K) : V.op (algebraMap K R b) = 0 := by
      change (Y.frame.frame _).op (f _) = 0
      rw [AlgHom.commutes,Y.frame.base]
    have he (j) : V.op (X.frame.x j) = if i=j then 1 else 0 := by
      change (Y.frame.frame i).op (f _) = _
      rw [← h,Y.frame.dual]
    have eq := X.frame.chain V hb a
    simp only [he,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] at eq
    exact eq

variable (A : Arrow X Y) {u v : R} (h : Proper.Localized A.f.toRingHom (u*v))
def extend : Arrow (X.away u) Y :=
  let e : IsUnit (A.f u) := isUnit_of_dvd_unit (map_dvd A.f (dvd_mul_right _ _)) h.unit
  let g := IsLocalization.Away.liftAlgHom (S := Localization.Away u) u e
  ofCoords g (fun i => (A.x i).trans (IsLocalization.Away.lift_eq u e _).symm)

theorem factor (x) : (extend A h).f ((Arrow.away X u).f x) = A.f x :=
  IsLocalization.Away.lift_eq u (isUnit_of_dvd_unit (map_dvd A.f (dvd_mul_right _ _)) h.unit) x

theorem localize : Proper.Localized (extend A h).f.toRingHom ((Arrow.away X u).f v) := by
  let f := (Arrow.away X u).f
  let g := (extend A h).f
  have eq (x) : g (f x) = A.f x := factor A h x
  have k : Proper.Localized f.toRingHom u := AlgebraicBundleResidue.Coordinates.away _ _ _
  have hu : IsUnit (f u) := k.unit
  have hi : IsUnit (A.f u) := by rw [← eq]; exact hu.map _
  change Proper.Localized g.toRingHom (f v)
  constructor
  · change IsUnit (g (f v))
    rw [eq]
    exact isUnit_of_dvd_unit (map_dvd A.f (dvd_mul_left _ _)) h.unit
  · intro y
    obtain ⟨n,x,hx⟩ := h.lift y
    obtain ⟨w,hw⟩ := hu.pow n
    refine ⟨n,↑w⁻¹ * f x,?_⟩
    change g (↑w⁻¹ * f x) = g (f v)^n * y
    apply (hi.pow n).mul_left_cancel
    change A.f x = A.f (u*v)^n * y at hx
    rw [eq,← mul_assoc,← mul_pow,← map_mul,← hx,← eq u,← map_pow,← hw,← map_mul,← mul_assoc,
      Units.mul_inv,one_mul,eq]
  intro y hy
  obtain ⟨j,b,hb⟩ := k.lift y
  change f b = f u ^ j * y at hb
  have hb' : A.f b = 0 := by rw [← eq,hb,map_mul,show g y = 0 from hy,mul_zero]
  obtain ⟨n,hn⟩ := h.kill b hb'
  refine ⟨n,(hu.pow (n+j)).mul_left_cancel ?_⟩
  have e := congrArg f hn
  simp only [map_mul,map_pow,mul_pow,hb,map_zero] at e
  rw [pow_add,mul_zero]
  linear_combination e

omit [Fintype I] in
theorem unit (b) (h : Proper.Localized A.f.toRingHom b) (hb : IsUnit b) : Bijective A.f := by
  constructor
  · intro x y e
    have he : A.f (x-y) = 0 := by rw [map_sub,e,sub_self]
    obtain ⟨n,hn⟩ := h.kill _ he
    exact sub_eq_zero.mp ((hb.pow n).mul_left_cancel (hn.trans (mul_zero _).symm))
  intro y
  obtain ⟨n,x,hx⟩ := h.lift y
  obtain ⟨w,hw⟩ := hb.pow n
  change A.f x = A.f b ^ n * y at hx
  exact ⟨↑w⁻¹*x,by rw [map_mul,hx,← map_pow,← hw,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]⟩

end Factor

end SharpPeriods.AlgebraicBundleLog


end

/-! ## Reinsertion of all exceptional fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLog

open AlgebraicBundleLine AlgebraicBundleCurve
namespace Factor
variable {K I : Type} [Field K] [Fintype I]
abbrev Property (K I : Type) [Field K] := ∀ {R : Type} [CommRing R] [Algebra K R], Sheet K R (Option I) → Prop

def Transport (Q : Property K I) :=
  ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    {X : Sheet K R (Option I)} {Y : Sheet K S (Option I)} (A : Arrow X Y), Bijective A.f → Q Y → Q X
def Fill (Q : Property K I) :=
  ∀ {R : Type} [CommRing R] [Algebra K R] (X : Sheet K R (Option I)) (a : K), Q (X.away (X.param a)) → Q X
def poly (c : K) (s : Multiset K) := Polynomial.C c * (s.map Line.param).prod
variable (Q : Property K I) (hi : Transport Q) (hf : Fill Q)
include hi hf in
theorem reinsert (c : K) (hc : c ≠ 0) (s : Multiset K) :
    ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    {X : Sheet K R (Option I)} {Y : Sheet K S (Option I)} (A : Arrow X Y),
    Proper.Localized A.f.toRingHom (Forms.poly X.frame (poly c s)) → Q Y → Q X := by
  induction s using Multiset.induction_on with
  | empty =>
    intro R S _ _ _ _ X Y A h hy
    refine hi A (unit A _ h ?_) hy
    simp only [poly,Multiset.map_zero,Multiset.prod_zero,mul_one,Forms.poly,Polynomial.aeval_C]
    exact (isUnit_iff_ne_zero.mpr hc).map _
  | cons a s ih =>
    intro R S _ _ _ _ X Y A h hy
    rw [show poly c (a ::ₘ s) = Line.param a * poly c s by
      simp only [poly,Multiset.map_cons,Multiset.prod_cons]; rw [mul_left_comm]] at h
    rw [show Forms.poly X.frame (Line.param a * poly c s) =
      Forms.poly X.frame (Line.param a) * Forms.poly X.frame (poly c s) from map_mul _ _ _,X.times_eq] at h
    apply hf X a
    refine ih (extend A h) ?_ hy
    rw [(Arrow.away X _).poly]
    exact localize A h

include hi hf in
theorem polynomial [IsAlgClosed K] {R : Type} [CommRing R] [Algebra K R]
    (X : Sheet K R (Option I)) (p : Polynomial K) (hp : p ≠ 0) (h : Q (X.away (Forms.poly X.frame p))) : Q X := by
  let A := Arrow.away X (Forms.poly X.frame p)
  refine reinsert Q hi hf p.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hp) p.roots A ?_ h
  have he : p = poly p.leadingCoeff p.roots := (IsAlgClosed.splits p).eq_prod_roots
  rw [← he]
  exact AlgebraicBundleResidue.Coordinates.away _ _ _
end Factor

end SharpPeriods.AlgebraicBundleLog
