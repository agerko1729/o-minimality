module

public import PeriodPureBirkhoff

@[expose] public section

/-! # Dual modules and derivatives of matrices over a complex algebra -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureTrace
open Matrix
variable {R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A)

abbrev M (J R:Type):=Matrix J J R
abbrev D (R A:Type) [CommRing R] [CommRing A] [Algebra R A]:=Module.Dual R A
abbrev rho := Algebra.leftMulMatrix b

abbrev action : Module A (D R A) where
  smul x v:=v.comp (LinearMap.mulLeft R x)
  one_smul v:=by apply LinearMap.ext;intro y;exact congrArg v (one_mul _)
  mul_smul x y v:=by
    apply LinearMap.ext;intro z
    exact congrArg v (by ring : x*y*z=y*(x*z))
  smul_zero _:=rfl
  smul_add _ _ _:=rfl
  add_smul x y v:=by
    apply LinearMap.ext;intro z
    change v ((x+y)*z)=v (x*z)+v (y*z)
    rw [add_mul,map_add]
  zero_smul v:=by
    apply LinearMap.ext;intro y
    change v (0*y)=0
    rw [zero_mul,map_zero]

attribute [local instance] action
omit [Algebra ℂ R] [Algebra ℂ A] [IsScalarTower ℂ R A] in
theorem act (x:A) (y:D R A) (z:A) : (x • y) z=y (x*z):=rfl

abbrev tower : IsScalarTower R A (D R A) := ⟨by
  intro r x y
  apply LinearMap.ext;intro z
  change y ((r • x)*z)=r • y (x*z)
  rw [smul_mul_assoc,map_smul]⟩

abbrev scalar : IsScalarTower ℂ A (D R A):=⟨by
  intro r x y
  apply LinearMap.ext;intro z
  change y ((r • x)*z)=r • y (x*z)
  rw [smul_mul_assoc]
  exact (y.restrictScalars ℂ).map_smul _ _⟩

variable (d:Derivation ℂ R R)

def deriv : M J R→ₗ[ℂ]M J R where
  toFun a i j:=d (a i j)
  map_add' x y:=by ext;exact map_add d _ _
  map_smul' a x:=by ext;exact d.toLinearMap.map_smul _ _

omit [DecidableEq J] in
theorem mul (x y:M J R):deriv d (x*y)=deriv d x*y+x*deriv d y:=by
  ext i j:1
  change d (∑k,x i k*y k j)=∑k,d (x i k)*y k j+∑k,x i k*d (y k j)
  rw [map_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _=>?_
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul];ring

theorem one : deriv d (1:M J R)=0:=by
  have k:=mul d (1:M J R) 1
  rw [mul_one,one_mul,mul_one] at k
  exact add_left_cancel ((add_zero _).trans k).symm

end SharpPeriods.PureTrace
