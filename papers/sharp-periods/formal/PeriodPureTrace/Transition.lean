module

public import PeriodPureTrace.Forms

@[expose] public section

/-! # The regular representation under a change of algebra basis -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureTrace
open Matrix
variable {R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A)

attribute [local instance] action tower scalar
variable (d:Derivation ℂ R R)

variable {S B:Type} [CommRing S] [CommRing B] [Algebra ℂ S] [Algebra ℂ B] [Algebra S B]
    [IsScalarTower ℂ S B] (c:Module.Basis J S B) (f:R→ₐ[ℂ]S) (t:A→ₐ[ℂ]B)
    (g:Derivation ℂ S S) (v:S) (eq:∀r,g (f r)=v*f (d r))

def transition : Matrix J J S:=fun i j=>c.equivFun (t (b j)) i

variable (l:∀x:R,t (algebraMap R A x)=algebraMap S B (f x))

omit [DecidableEq J] [IsScalarTower ℂ R A] [IsScalarTower ℂ S B] in
include l in
theorem equivariant (x:R) (y:A):t (x • y)=f x • t y:=by
  rw [Algebra.smul_def,map_mul,l,Algebra.smul_def]

omit [IsScalarTower ℂ R A] [IsScalarTower ℂ S B] [DecidableEq J] in
include l in
theorem coordinates (x:A) : c.equivFun (t x)=transition b c t *ᵥ (f ∘ b.equivFun x):=by
  have a: t x=∑k,f (b.equivFun x k) • t (b k):=by
    nth_rw 1 [←b.sum_repr x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _=>equivariant f t l _ _
  rw [a,map_sum]
  funext i;rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm];rfl

omit [Algebra ℂ R] [Algebra ℂ A] [IsScalarTower ℂ R A] in
theorem action_coord (x y:A) : b.equivFun (x*y)=rho b x *ᵥ b.equivFun y:=by
  have a:x*y=∑j,b.equivFun y j • (x*b j):=by
    nth_rw 1 [←b.sum_repr y]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _=>mul_smul_comm _ _ _
  rw [a,map_sum];funext i;rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _=>?_
  change _=rho b x i j*b.equivFun y j
  rw [map_smul,Pi.smul_apply,smul_eq_mul,Algebra.leftMulMatrix_eq_repr_mul,mul_comm];rfl

omit [IsScalarTower ℂ R A] [IsScalarTower ℂ S B] in
include l in
theorem intertwine (x:A) :
    rho c (t x)*transition b c t=transition b c t*f.mapMatrix (rho b x):=by
  ext i j:1
  change (rho c (t x) *ᵥ c.equivFun (t (b j))) i=_
  rw [←action_coord,←map_mul,coordinates b c f t l]
  refine Finset.sum_congr rfl fun k _=>?_
  change _=transition b c t i k*f (rho b x k j)
  rw [Algebra.leftMulMatrix_eq_repr_mul];rfl

def transport (h:IsUnit (transition b c t)):Transport b c f t where
  M:=h.unit
  inter x:=by rw [IsUnit.unit_spec];exact intertwine b c f t l x

end SharpPeriods.PureTrace
