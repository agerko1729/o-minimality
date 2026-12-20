module

public import PeriodSchmidNorm.Pairing
public import PeriodSchmidNorm.Weights

@[expose] public section

/-! # The weighted shift, its adjoint, and the square identity on a nilpotent chain. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidNorm
open Hodge
variable {r : ℕ}

abbrev Seq (r : ℕ) := ℕ → Vec r
variable (k : ℕ) (z : ℂ) (H : Mat r) (x y t : Seq r)
def Q := ∑i∈Finset.range (k+1),w k i z * P H (x i) (y i)

def next (x : Seq r) : Seq r := fun i => x (i+1)
def prev (k : ℕ) (z : ℂ) (x : Seq r) : Seq r := fun i => b k i z • x (i-1)
def act (M : Mat r) (x : Seq r) : Seq r := fun i => M *ᵥ x i
def diag (k : ℕ) (z : ℂ) (x : Seq r) : Seq r := fun i => a k i z • x i

theorem q_add₁ : Q k z H (x+y) t = Q k z H x t + Q k z H y t := by
  simp only [Q,Pi.add_apply,add₁,mul_add,Finset.sum_add_distrib]
theorem q_add₂ : Q k z H x (y+t) = Q k z H x y + Q k z H x t := by
  simp only [Q,Pi.add_apply,add₂,mul_add,Finset.sum_add_distrib]
theorem q_sub₁ : Q k z H (x-y) t = Q k z H x t - Q k z H y t := by
  simp only [Q,Pi.sub_apply,sub₁,mul_sub,Finset.sum_sub_distrib]
theorem q_sub₂ : Q k z H x (y-t) = Q k z H x y - Q k z H x t := by
  simp only [Q,Pi.sub_apply,sub₂,mul_sub,Finset.sum_sub_distrib]
theorem q_scale₁ (d : ℝ) : Q k z H (d • x) y = d * Q k z H x y := by
  simp only [Q,Pi.smul_apply,scale₁,Finset.mul_sum,mul_left_comm d]
theorem q_scale₂ (d : ℝ) : Q k z H x (d • y) = d * Q k z H x y := by
  simp only [Q,Pi.smul_apply,scale₂,Finset.mul_sum,mul_left_comm d]

theorem commutator : next (prev k z x) - prev k z (next x) = (-z.im⁻¹) • diag k z x := by
  funext i
  have e : prev k z (next x) i = b k i z • x i := by
    cases i with
    | zero => simp [prev,b_zero]
    | succ i => rfl
  rw [Pi.sub_apply,e]
  change b k (i+1) z • x i - b k i z • x i = (-z.im⁻¹) • (a k i z • x i)
  rw [←sub_smul,balance,smul_smul,div_eq_mul_inv,neg_mul,mul_comm]

theorem forward (hz : z∈upper) (hx : x (k+1)=0) : Q k z H (next x) y = Q k z H x (prev k z y) := by
  unfold Q
  rw [Finset.sum_range_succ,Finset.sum_range_succ']
  simp only [next,prev,hx,b_zero,zero_smul,zero₁,zero₂,mul_zero,add_zero,Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [scale₂,←mul_assoc,shift k i hz (Finset.mem_range.mp hi)]

theorem q_slide {M : Mat r} (h : Adjoint H M M) :
    Q k z H x (act M y) = Q k z H (act M x) y := by
  simp only [Q,act,slide h]

section
variable (hh : H.PosDef)
include hh

theorem comm : Q k z H x y = Q k z H y x := by
  unfold Q
  exact Finset.sum_congr rfl fun i _ => congrArg _ (symmetric H _ _ hh.isHermitian)

variable (hz : z∈upper)
include hz

theorem psd : 0≤Q k z H x x :=
  Finset.sum_nonneg fun i hi => mul_nonneg (w_pos k i hz (by simpa using hi)).le (nonneg H _ hh)

theorem pd (hx : x 0 ≠ 0) : 0<Q k z H x x :=
  Finset.sum_pos' (fun i hi => mul_nonneg (w_pos k i hz (by simpa using hi)).le (nonneg H _ hh))
    ⟨0,by simp,mul_pos (w_pos k 0 hz (by omega)) (positive H _ hh hx)⟩

theorem cs (hx : 0<Q k z H x x) : (Q k z H x y)^2 ≤ Q k z H x x * Q k z H y y := by
  have e := psd k z H (Q k z H x y • x - Q k z H x x • y) hh hz
  simp only [q_sub₁,q_sub₂,q_scale₁,q_scale₂,comm k z H y x hh] at e
  apply le_of_mul_le_mul_left _ hx
  linarith only [e]

end

variable (k : ℕ) (z : ℂ) (H : Mat r) (x : Seq r) (hh : H.PosDef) (hz : z∈upper)
    (hx : x (k+1)=0)
include hh hz hx

theorem equal_cross : Q k z H x (prev k z x) = Q k z H x (next x) := by
  rw [←forward k z H _ _ hz hx,comm k z H _ _ hh]

theorem excess : Q k z H (prev k z x) (prev k z x) - Q k z H (next x) (next x) =
    -z.im⁻¹ * Q k z H x (diag k z x) := by
  have e : prev k z x (k+1)=0 := by rw [prev,b_last,zero_smul]
  rw [←forward k z H _ _ hz e,comm k z H _ x hh,forward k z H _ _ hz hx,
    ←q_sub₂,commutator,q_scale₂]

theorem cross {M : Mat r} (h : Adjoint H M M) :
    Q k z H (act M x) (prev k z x) = Q k z H (act M x) (next x) := by
  have e : act M x (k+1)=0 := by rw [act,hx,mulVec_zero]
  rw [←forward k z H _ _ hz e,show next (act M x) = act M (next x) from rfl,
    ←q_slide _ _ _ _ _ h,comm k z H _ _ hh]

theorem square {M : Mat r} (h : Adjoint H M M) (h2 : x (k+2)=0) :
    let X := act M x - next x - prev k z x
    Q k z H X X = Q k z H (act M x) (act M x) + 2*Q k z H x (next (next x)) +
      2*Q k z H (next x) (next x) - 4*Q k z H (act M x) (next x) - z.im⁻¹ * Q k z H x (diag k z x) := by
  have s := excess k z H x hh hz hx
  have t : Q k z H (next x) (prev k z x) = Q k z H x (next (next x)) := by
    rw [←forward k z H (next x) x hz h2,comm k z H _ _ hh]
  dsimp only
  simp only [q_sub₁,q_sub₂,comm k z H (next x) (act M x) hh,comm k z H (prev k z x) (act M x) hh,
    comm k z H (prev k z x) (next x) hh,cross k z H x hh hz hx h,t]
  linarith only [s]
end SharpPeriods.SchmidNorm
