module

public import PeriodPureFiniteLine.Separable

@[expose] public section

/-! # Rank one over the fraction field and identities on the projective module -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureFiniteLine
open PureTrace
open PureCurve (Generator)
variable {R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A)

attribute [local instance] action tower scalar
variable [IsDomain R] [IsDomain A]

variable (G:Generator ℂ R)

omit [DecidableEq J] in
include b in
theorem span (v:Ω A) : ∃a c:A,a≠0 ∧ a • v=c • root (A:=A) G:=by
  refine DeRham.one_induction (P:=fun v=>∃a c:A,a≠0 ∧ a • v=c • root (A:=A) G)
    (point b G) ⟨1,0,one_ne_zero,by rw [smul_zero,zero_smul]⟩ ?_ ?_ v
  · rintro x y ⟨a,c,h,k⟩ ⟨t,d,n,l⟩
    refine ⟨a*t,t*c+a*d,mul_ne_zero h n,?_⟩
    rw [smul_add,add_smul,mul_smul,mul_smul,smul_comm a t x,k,l,mul_smul,mul_smul]
  rintro z x ⟨a,c,h,k⟩
  exact ⟨a,z*c,h,by rw [smul_comm,k,mul_smul]⟩

variable [Module.Projective A (Ω A)]

omit [DecidableEq J] in
include b G in
theorem line (l:Ω A→ₗ[A]A) (v w:Ω A):l v • w=l w • v:=by
  obtain ⟨a,c,h,k⟩:=span b G v
  obtain ⟨t,d,n,m⟩:=span b G w
  have q:a*l v=c*l (root G):=by simpa only [map_smul,smul_eq_mul] using congrArg l k
  have u:t*l w=d*l (root G):=by simpa only [map_smul,smul_eq_mul] using congrArg l m
  apply smul_right_injective (Ω A) (mul_ne_zero h n)
  change (a*t) • l v • w=(a*t) • l w • v
  calc
    _=(a*l v) • (t • w):=by rw [mul_smul,mul_smul,smul_comm t]
    _=(t*l w) • (a • v):=by rw [q,u,m,k,←mul_smul,←mul_smul];congr 1;ring
    _=_:=by rw [mul_smul,mul_smul,smul_comm (l w) a,smul_comm t a]

end SharpPeriods.PureFiniteLine
