module

public import PeriodPureTrace.Matrices

@[expose] public section

/-! # The trace of the derivative of the regular representation -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureTrace
open Matrix
variable {R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A)

attribute [local instance] action tower scalar
variable (d:Derivation ℂ R R)

def pair (x:A):D R A:=
  ((traceLinearMap J R R).comp (LinearMap.mulRight R (deriv d (rho b x)))).comp (rho b).toLinearMap

omit [Algebra ℂ A] [IsScalarTower ℂ R A] in
theorem trace (x y:A):pair b d x y=(rho b y*deriv d (rho b x)).trace:=rfl

omit [Algebra ℂ R] [Algebra ℂ A] [IsScalarTower ℂ R A] in
theorem commute (x y:A):rho b x*rho b y=rho b y*rho b x:=by rw [←map_mul,←map_mul,mul_comm]

def connection : Derivation ℂ A (D R A) where
  toFun:=pair b d
  map_add' x y:=by
    apply LinearMap.ext;intro z
    change pair b d (x+y) z=pair b d x z+pair b d y z
    simp only [trace,map_add,mul_add,Matrix.trace_add]
  map_smul' c x:=by
    apply LinearMap.ext;intro z
    change pair b d (c • x) z=c • pair b d x z
    have h:rho b (c • x)=c • rho b x:=map_smul ((rho b).restrictScalars ℂ) _ _
    rw [trace,trace,h,map_smul,mul_smul_comm,Matrix.trace_smul]
  map_one_eq_zero' := by
    apply LinearMap.ext;intro z
    change pair b d 1 z=0
    rw [trace,map_one,one,mul_zero,Matrix.trace_zero]
  leibniz' x y:=by
    apply LinearMap.ext;intro z
    change pair b d (x*y) z=pair b d y (x*z)+pair b d x (y*z)
    rw [trace,trace,trace,map_mul (rho b),map_mul (rho b),map_mul (rho b),mul,mul_add,Matrix.trace_add,←mul_assoc,←mul_assoc,
      trace_mul_cycle,commute b z x,add_comm]

abbrev Ω (A:Type) [CommRing A] [Algebra ℂ A]:=KaehlerDifferential ℂ A
abbrev δ (A:Type) [CommRing A] [Algebra ℂ A]:=KaehlerDifferential.D ℂ A

def res : Ω A→ₗ[A] D R A:=(connection b d).liftKaehlerDifferential

theorem formula (x y:A):res b d (δ A x) y=(rho b y*deriv d (rho b x)).trace:=by
  rw [res,Derivation.liftKaehlerDifferential_comp_D]
  rfl

end SharpPeriods.PureTrace
