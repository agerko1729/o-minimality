module

public import PeriodPurePlane

@[expose] public section

/-! # Smoothness of the two Fermat charts in every positive degree -/

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PureFermat
open PurePlane
open PureCurve (P)
open MvPolynomial
variable {A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {n:ℕ}
variable (m:ℕ)

def form:Poly:=X 0^(m+1)+X 1^(m+1)+X 2^(m+1)

theorem coefficient : aeval axis (form m)=1:=by
  simp [form,axis]

def equation:Equation m where
  F:=form m
  degree:=((isHomogeneous_X_pow _ _).add (isHomogeneous_X_pow _ _)).add (isHomogeneous_X_pow _ _)
  nonzero:=by
    intro z
    have h:=coefficient m
    rw [z,map_zero] at h
    exact zero_ne_one h

abbrev H:=reciprocal (equation m).degree (coefficient m)
abbrev x:Polynomial P := Polynomial.C Polynomial.X
abbrev y:Polynomial P := Polynomial.X
def f:=1+x^(m+1)+y^(m+1)

theorem west : (H m).f=f m:=by
  change cut 1 Polynomial.X (form m)=_
  simp [cut,form,f]

theorem east : (H m).g=f m:=by
  change cut Polynomial.X 1 (form m)=_
  simp [cut,form,f,add_comm]

open PureAdjunction (dx dy fx fy q)
abbrev L:=PureCurve.affine

theorem horizontal : dx L (f m)=(m+1:ℕ) • x^m:=by
  have a:dx L x=1:=by rw [x,PureAdjunction.dx_C,show L.D Polynomial.X=1 from PureCurve.dx_X,map_one]
  simp only [f,map_add,Derivation.map_one_eq_zero,Derivation.leibniz_pow,a,show dx L y=0 from PureAdjunction.dx_X _,
    Nat.add_sub_cancel,smul_zero,zero_add,add_zero,smul_eq_mul,mul_one,mul_zero]

theorem vertical : dy P (f m)=(m+1:ℕ) • y^m:=by
  simp only [f,map_add,Derivation.map_one_eq_zero,Derivation.leibniz_pow,show dy P x=0 from PureAdjunction.dy_C _,
    show dy P y=1 from PureAdjunction.dy_X, Nat.add_sub_cancel,smul_zero,zero_add,smul_eq_mul,mul_one,mul_zero]

theorem regular : PureAdjunction.Regular L (f m):=by
  let z:=q (f m)
  have k:1+z x^(m+1)+z y^(m+1)=0:=by
    have t:z (1+x^(m+1)+y^(m+1))=0:=PureAdjunction.q_f _
    simpa only [map_add,map_one,map_pow] using t
  have u:IsUnit ((m+1:ℕ):PureAdjunction.A (f m)):=by
    have h:IsUnit ((m+1:ℕ):ℂ):=isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    simpa only [map_natCast] using h.map (algebraMap ℂ (PureAdjunction.A (f m)))
  obtain ⟨w,v⟩:=u.exists_left_inv
  refine ⟨-w*z x,-w*z y,?_⟩
  rw [fx,fy,horizontal,vertical,nsmul_eq_mul,nsmul_eq_mul,map_mul,map_mul,map_natCast,map_pow,map_pow]
  dsimp only [z] at k ⊢
  linear_combination -(q (f m) x^(m+1)+q (f m) y^(m+1))*v-k

end SharpPeriods.PureFermat
