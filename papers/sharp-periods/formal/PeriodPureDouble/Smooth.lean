module

public import PeriodPureDouble.Transition
public import PeriodAlgebraicBundleSmooth

@[expose] public section

/-! # An explicit lifting proof of smoothness for a quadratic cover -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureDouble
open PureCurve

variable {R A : Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
  (f : R)

variable (B : Generator ℂ R) (d : R) (hd : d+d = B.D f)

/-- A square-zero infinitesimal change of the base coordinate. -/
def move (p : R →ₐ[ℂ] A) (t : A) (ht : t*t=0) : R →ₐ[ℂ] A where
  toFun z := p z + t*p (B.D z)
  map_zero' := by simp
  map_add' x y := by simp only [map_add];ring
  map_one' := by simp
  map_mul' x y := by
    simp only [Derivation.leibniz,smul_eq_mul,map_mul,map_add]
    linear_combination -(p (B.D x)*p (B.D y)) * ht
  commutes' z := by simp

variable {f B} (F : Branch f B)

theorem correction (p : R →ₐ[ℂ] A) (w r : A) (e : r = w*w-p f) (h : r*r=0)
    (z : A) (hz : z+z=1) :
    (w-z*p F.a*w*r)*(w-z*p F.a*w*r) = p f + (z*p F.b*r) * p (B.D f) := by
  have a := congrArg p F.bezout
  simp only [map_mul,map_add,map_one] at a
  rw [←F.deriv,map_add]
  linear_combination (2*z*p F.a*r-1)*e + ((z*p F.a*w)^2-2*z*p F.a)*h -2*z*r*a -r*hz

include F in
theorem Branch.formal [Algebra.FormallySmooth ℂ R] : Algebra.FormallySmooth ℂ (Double f) := by
  refine Algebra.FormallySmooth.iff_comp_surjective.mpr fun A _ _ I h q => ?_
  let Q := Ideal.Quotient.mkₐ ℂ I
  obtain ⟨p,hp⟩ := (Algebra.FormallySmooth.iff_comp_surjective.mp
    (inferInstance : Algebra.FormallySmooth ℂ R)) I h (q.comp (c f))
  have hp' (x) : Q (p x) = q (c f x) := DFunLike.congr_fun hp x
  obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective (q (y f))
  change Q w = q (y f) at hw
  let r := w*w-p f
  have hr : Q r = 0 := by rw [show r = _ from rfl,map_sub,map_mul,hw,hp',←map_mul,square,sub_self]
  have hr' : r*r = 0 := by
    have v := Ideal.Quotient.eq_zero_iff_mem.mp hr
    have u := Ideal.mul_mem_mul v v
    rw [←pow_two I,h] at u;exact u
  let z := algebraMap ℂ A (1/2)
  have hz : z+z = 1 := by unfold z;rw [←map_add];norm_num
  let t := z*p F.b*r
  have ht : t*t = 0 := by unfold t;rw [mul_mul_mul_comm,hr',mul_zero]
  let a := w-z*p F.a*w*r
  let v := move B p t ht
  have ha : a*a = v f := correction F p w r rfl hr' z hz
  refine ⟨evaluate f v a ha,hom_ext f ?_ ?_⟩
  · intro x
    change Q (evaluate f v a ha (c f x)) = _
    rw [evaluate_c]
    change Q (p x + (z*p F.b*r)*p (B.D x)) = _
    rw [map_add,map_mul,map_mul,hr,mul_zero,zero_mul,add_zero,hp']
  change Q (evaluate f v a ha (y f)) = _
  rw [evaluate_y]
  change Q (w-z*p F.a*w*r) = _
  rw [map_sub,map_mul,hr,mul_zero,sub_zero,hw]

include F in
theorem Branch.smooth [Algebra.Smooth ℂ R] : Algebra.Smooth ℂ (Double f) :=
  ⟨F.formal,Algebra.FinitePresentation.of_finiteType.mp (Algebra.FiniteType.trans (S:=R) inferInstance inferInstance)⟩

end SharpPeriods.PureDouble
