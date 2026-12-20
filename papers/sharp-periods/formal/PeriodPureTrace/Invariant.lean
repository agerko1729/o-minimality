module

public import PeriodPureTrace.Connection

@[expose] public section

/-! # Cyclic trace under conjugation and change of derivation -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureTrace
open Matrix
variable {R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A)

attribute [local instance] action tower scalar
variable (d:Derivation ℂ R R)

theorem invariant (U:(M J R)ˣ) (a t x y:M J R)
    (ha:x*↑U=↑U*a) (ht:y*↑U=↑U*t) (c:x*y=y*x):
    (y*deriv d x).trace=(t*deriv d a).trace:=by
  let u:M J R:=U
  let v:M J R:=↑(U⁻¹)
  have uv:u*v=1:=Units.mul_inv U
  have vu:v*u=1:=Units.inv_mul U
  change x*u=u*a at ha
  change y*u=u*t at ht
  have av:a*v=v*x:=by
    apply U.isUnit.mul_left_cancel
    change u*(a*v)=u*(v*x)
    rw [←mul_assoc,←ha,mul_assoc,uv,mul_one,←mul_assoc,uv,one_mul]
  have h:=congrArg (deriv d) ha
  rw [mul,mul] at h
  have k:= congrArg (fun z:M J R=>(y*z*v).trace) h
  simp only [mul_add,add_mul,Matrix.trace_add] at k
  have h₁:(y*(deriv d x*u)*v).trace=(y*deriv d x).trace:=by
    rw [mul_assoc,mul_assoc,uv,mul_one]
  have h₂:(y*(u*deriv d a)*v).trace=(t*deriv d a).trace:=by
    rw [←mul_assoc y u,ht,trace_mul_cycle,←mul_assoc,vu,one_mul]
  have h₃:(y*(deriv d u*a)*v).trace=(y*(x*deriv d u)*v).trace:=by
    rw [mul_assoc,mul_assoc,av,←mul_assoc (deriv d u),←mul_assoc,trace_mul_cycle,c]
    simp only [mul_assoc]
  rw [h₁,h₂,h₃,add_comm] at k
  exact add_left_cancel k

variable {S:Type} [CommRing S] [Algebra ℂ S] (f:R→ₐ[ℂ] S) (g:Derivation ℂ S S) (w:S)
    (eq:∀r,g (f r)=w*f (d r))
include eq in
theorem change (x y:M J R):
    (f.mapMatrix y*deriv g (f.mapMatrix x)).trace=w*f ((y*deriv d x).trace):=by
  have k:deriv g (f.mapMatrix x)=w • f.mapMatrix (deriv d x):=by
    ext i j:1; exact eq _
  rw [k,mul_smul_comm,←map_mul (f.mapMatrix),Matrix.trace_smul,smul_eq_mul]
  congr 1
  unfold Matrix.trace
  rw [map_sum];rfl

end SharpPeriods.PureTrace
