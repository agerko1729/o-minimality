module

public import PeriodPureDisk
public import PeriodPureRotation.Riemann

@[expose] public section

/-! # The sign of a real quadratic form with no nontrivial zeros -/

noncomputable section

open Set Function
open scoped Classical ComplexOrder
namespace SharpPeriods.PureRiemann
open RationalHodge FiniteHodge PureDegeneration PureRotation

variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (h : Hodge.Full L)
variable (B : Bil V) (U : Submodule ℂ V)

def q (x : V) := Complex.I * B x (cc h x)

theorem q_real (real : ∀x y,star (B x y) = B (cc h x) (cc h y))
    (skew : ∀x y,B x y = -B y x) (x:V) : (q h B x).im=0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (Complex.I * B x (cc h x))=_
  rw [star_mul',real,involution,skew]
  simp [q]

theorem line (x y : V) (t : ℝ) :
    (q h B (x+(t:ℂ) • y)).re = (q h B x).re + t * (Complex.I * (B x (cc h y)+B y (cc h x))).re
      + t^2* (q h B y).re := by
  have e : q h B (x+(t:ℂ) • y) = q h B x + (t:ℂ) * (Complex.I * (B x (cc h y)+B y (cc h x)))
      + (t^2:ℝ) * q h B y := by
    unfold q
    rw [map_add (cc h),map_smulₛₗ (cc h)]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      Complex.ofReal_pow,Complex.conj_ofReal]
    ring
  simp only [e,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem root {a c:ℝ} (ha:0<a) (hc:c<0) (b:ℝ) : ∃t:ℝ,a+t*b+t^2*c=0 := by
  have d : 0 ≤ b^2 - 4*a*c := sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hc.le).trans (sq_nonneg _))
  use (-b+Real.sqrt (b^2-4*a*c))/(2*c)
  have e:=Real.sq_sqrt d
  generalize Real.sqrt (b^2-4*a*c)=u at *
  field_simp [hc.ne]
  nlinarith

theorem sign (real : ∀x:V,(q h B x).im=0) (nz : ∀x∈U,q h B x=0 → x=0) :
    (∀x∈U,x≠0 → 0<q h B x) ∨ (∀x∈U,x≠0 → 0<q h (-B) x) := by
  have test (x:V) (hx:x∈U) (n:x≠0) : (q h B x).re ≠ 0 :=
    fun e => n (nz x hx (Complex.ext e (real x)))
  by_cases p:∃x∈U,0<(q h B x).re
  · left
    obtain ⟨x,hx,ex⟩:=p
    intro y hy n
    refine RCLike.pos_iff.mpr ⟨?_,real y⟩
    rcases lt_or_gt_of_ne (test y hy n) with ey|ey
    · obtain ⟨t,ht⟩:=root ex ey (Complex.I * (B x (cc h y)+B y (cc h x))).re
      rw [←line] at ht
      have w:=nz _ (U.add_mem hx (U.smul_mem _ hy)) (Complex.ext ht (real _))
      have v:x=0+((-t:ℝ):ℂ) • y:=by
        rw [zero_add,Complex.ofReal_neg,neg_smul]
        exact eq_neg_of_add_eq_zero_left w
      rw [v,line] at ex
      simp only [q,map_zero,LinearMap.zero_apply,mul_zero,Complex.zero_re,add_zero,zero_add] at ex
      exact False.elim ((not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ey.le)) ex)
    exact ey
  push Not at p
  right
  intro x hx n
  rw [show q h (-B) x = - q h B x by simp [q]]
  exact RCLike.pos_iff.mpr ⟨neg_pos.mpr (lt_of_le_of_ne (p x hx) (test x hx n)),neg_eq_zero.mpr (real x)⟩

end SharpPeriods.PureRiemann
