module

public import PeriodBoundaryDual.Reflection

@[expose] public section

/-!
# The perfect pairing of reflected rational specialization grades
-/

namespace SharpPeriods.BoundaryDual

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV

set_option autoImplicit false

noncomputable section

/-!
## Evaluation and the residue pairing on a pair of neighboring lattices
-/

section d22eval

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)

def inclusion : O→ₗ[ℂ]K := (Algebra.linearMap O K).restrictScalars ℂ
def specialize : O→ₗ[ℂ]ℂ where
  toFun := place.residue
  map_add' := map_add _
  map_smul' x y := by rw [Algebra.smul_def,map_mul];rfl

theorem extension : ∃l:K→ₗ[ℂ]ℂ,∀x:O,l (inc x)=place.residue x := by
  obtain ⟨f,hf⟩ := inclusion.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (IsFractionRing.injective O K))
  exact ⟨specialize.comp f,fun x=>congrArg specialize (LinearMap.congr_fun hf x)⟩

/-- Only values on holomorphic germs occur in the residue pairing. -/
def eval := extension.choose
theorem eval_inc (x:O) : eval (inc x)=place.residue x := extension.choose_spec x
theorem simple_pole {z:K} (hz:t*z∈hol) : eval (t*z)=0 ↔ z∈hol := by
  obtain ⟨a,ha⟩ := hz
  constructor
  · rw [←ha,eval_inc]
    intro h
    obtain ⟨y,hy⟩ := (place.divides a).mp h
    rw [hy,map_mul] at ha
    exact ⟨y,mul_left_cancel₀ nz ha⟩
  rintro ⟨y,rfl⟩
  rw [←map_mul,eval_inc,map_mul,show place.residue X=0 from rfl,zero_mul]
theorem eval_euler {z:K} (hz:z∈hol) : eval (euler.op z)=0 := by
  obtain ⟨a,rfl⟩ := hz
  change eval (t*differential.op (inc a))=0
  rw [differential_inc]
  exact (simple_pole (hol.mul_mem (includes _) (includes _))).mpr (includes _)

def form (r:ℕ) := LinearMap.mk₂ ℂ (fun x y:Row K r=>eval (t*(x ⬝ᵥ y)))
  (fun _ _ _=>by rw [add_dotProduct,mul_add,map_add])
  (fun _ _ _=>by rw [smul_dotProduct,mul_smul_comm,map_smul])
  (fun _ _ _=>by rw [dotProduct_add,mul_add,map_add])
  (fun _ _ _=>by rw [dotProduct_smul,mul_smul_comm,map_smul])
theorem form_comm (x y:Row K r) : form r x y=form r y x := by
  change eval (t*(x ⬝ᵥ y))=eval (t*(y ⬝ᵥ x))
  rw [dotProduct_comm]
theorem integrable (x y:Row K r) (hx:x ⬝ᵥ y∈hol) : form r x y=0 :=
  (simple_pole (hol.mul_mem (includes _) hx)).mpr hx
theorem conjugate (x y:Row K r) (hz:t*(x ⬝ᵥ y)∈hol) :
    form r (operator A x) y + form r x (operator (dual A) y)= -form r x y := by
  have he := eval_euler hz
  rw [euler.product,euler_X,connection_rule A,mul_add,map_add,map_add] at he
  exact eq_neg_of_add_eq_zero_right he

variable {Q:Submodule O (Row K r)}
theorem paired (hp:lower P X≤Q) {x y:Row K r} (hx:x∈P) (hy:y∈pairs Q) : t*(x ⬝ᵥ y)∈hol := by
  have hh := hy (X • x) (hp (lower_mem P X hx))
  rw [dotProduct_comm,←IsScalarTower.algebraMap_smul K,smul_dotProduct] at hh
  exact hh
theorem radical (hp:lower P X≤Q) {y:Row K r} (hy:y∈pairs Q) :
    (∀x∈P,form r x y=0) ↔ y∈pairs P := by
  constructor
  · intro hv x hx
    rw [dotProduct_comm]
    exact (simple_pole (paired hp hx hy)).mp (hv x hx)
  intro hv x hx
  rw [form_comm]
  exact integrable _ _ (hv _ hx)

end d22eval

/-!
## The perfect pairing of reflected rational specialization grades
-/

section d22graded

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)

open BoundaryFlag (Below)
local notation "D" => dual A
local notation "β" => 1-a

def inside (y:complex (V (dual A) (1-a))) : Module.Dual ℂ (Gr A a) :=
  (Below _ _).liftQ ((form r y.val).comp (complex (V A a)).subtype) (by
    intro x hx
    have hy := (right' h a).ge y.prop
    exact integrable _ _ (hy x.val hx))

def linear : complex (V D β)→ₗ[ℂ]Module.Dual ℂ (Gr A a) where
  toFun := inside h a
  map_add' x y := LinearMap.ext fun w=>by
    obtain ⟨v,rfl⟩ := (Below _ _).mkQ_surjective w
    exact LinearMap.congr_fun (map_add (form r) x.val y.val) v.val
  map_smul' b y := LinearMap.ext fun w=>by
    obtain ⟨v,rfl⟩ := (Below _ _).mkQ_surjective w
    exact LinearMap.congr_fun (map_smul (form r) b y.val) v.val

def residue : Gr D β→ₗ[ℂ]Module.Dual ℂ (Gr A a) :=
  (Below _ _).liftQ (linear h a) (by
    intro y hy
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (Below _ _).mkQ_surjective x
    exact integrable _ _ ((left h a).ge hy v.val v.prop))

theorem residue_apply (x:complex (V A a)) (y:complex (V D β)) :
    residue h a (gr D β y) (gr A a x)=form r y.val x.val := rfl

theorem right_nondegenerate : Injective (residue h a) := by
  rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨y,rfl⟩ := (Below _ _).mkQ_surjective z
  apply (killed _).mpr
  apply (left h a).le
  apply (radical (ordered h a).1 ((right' h a).ge y.prop)).mp
  intro x hx
  rw [form_comm]
  exact LinearMap.congr_fun hz (gr A a ⟨x,hx⟩)

theorem left_nondegenerate : Injective (residue h a).flip := by
  rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨x,rfl⟩ := (Below _ _).mkQ_surjective z
  apply (killed _).mpr
  have hp := left (spec h) (1-a)
  have hq := right' (spec h) (1-a)
  rw [twice,sub_sub_cancel] at hp hq
  apply hp.le
  apply (radical (ordered (spec h) _).1 (hq.ge x.prop)).mp
  intro y hy
  exact LinearMap.congr_fun hz (gr D β ⟨y,hy⟩)

theorem perfect : Bijective (residue h a) := by
  let _ := dimension h a
  let _ := dimension (spec h) (1-a)
  have h₁ := LinearMap.finrank_le_finrank_of_injective (right_nondegenerate h a)
  have h₂ := LinearMap.finrank_le_finrank_of_injective (left_nondegenerate h a)
  rw [Subspace.dual_finrank_eq] at h₂
  have hr := le_antisymm h₁ (Subspace.dual_finrank_eq.le.trans h₂)
  exact ⟨right_nondegenerate h a,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp (right_nondegenerate h a)⟩

def identification := LinearEquiv.ofBijective (residue h a) (perfect h a)

set_option maxHeartbeats 1800000 in
theorem adjoint_N (x:Gr A a) (y:Gr D β) :
    residue h a (N (spec h) β y) x= -residue h a y (N h a x) := by
  obtain ⟨u,rfl⟩ := (Below _ _).mkQ_surjective x
  obtain ⟨v,rfl⟩ := (Below _ _).mkQ_surjective y
  change residue h a (N (spec h) β (gr D β v)) (gr A a u)= -residue h a (gr D β v) (N h a (gr A a u))
  rw [N_apply,N_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,
    residue_apply,residue_apply,residue_apply]
  have ht := conjugate (A:=A) _ _ (paired (ordered h a).1 u.prop ((right' h a).ge v.prop))
  change form r (operator D v.val) u.val - ((1-a-1:ℚ):ℂ) * form r v.val u.val =
    -(form r v.val (operator A u.val) - ((a-1:ℚ):ℂ) * form r v.val u.val)
  rw [form_comm (operator D _) _,form_comm v.val,form_comm v.val]
  push_cast
  linear_combination ht

end d22graded

end
end SharpPeriods.BoundaryDual
