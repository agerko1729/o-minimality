module

public import PeriodDeligneTracedMotion

@[expose] public section

/-! # The logarithm of a length-two orbit in any normalized chart -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLinearLog
open Hodge (Vec)
open Matrix Exponential BoundaryLattice
open BoundaryProjection (Inter)
open BoundaryDisc (power)
open scoped Matrix.Norms.Operator
variable {r:ℕ} {v k:Vec r} {B:Mat r} {I:Set ℚ}
abbrev block : Mat 2 := !![0,1;0,0]
theorem nil : block^2=0 := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [block,pow_two,Matrix.mul_apply,Fin.sum_univ_two]
theorem evolution (z:ℂ) : power block z=1+z • block:=LogarithmicRows.Frame.power _ nil z

def pair (v k:Vec r) : Vec 2→ₗ[ℂ]Vec r :=
  (LinearMap.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) 0).smulRight v+
  (LinearMap.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) 1).smulRight k
theorem linear (h:Separate I) (q:0∈I) (u:Labels I B)
    (a:v ᵥ* power B turn=v+turn • k) (b:k ᵥ* power B turn=k) :
    v ᵥ* B=k ∧ ∀z,v ᵥ* power B z=v+z • k := by
  let f:=pair v k
  have e (t:Vec 2) : f t=t 0 • v+t 1 • k:=rfl
  have p (t:Vec 2) : f (t ᵥ* block)=t 0 • k:=by
    rw [e];simp [vecMul,dotProduct,Fin.sum_univ_two,block]
  have s : Inter f (power block turn) (power B turn) := by
    intro t
    rw [evolution,vecMul_add,vecMul_one,vecMul_smul,map_add,map_smul,p,e,
      add_vecMul,smul_vecMul,smul_vecMul,a,b,smul_add,smul_comm turn]
    abel
  have g:=s.residue h ((nil_labels ⟨2,nil⟩).mono (singleton_subset_iff.mpr q)) u
  let t:Vec 2:=![1,0]
  have m:f t=v:=by simp [e,t]
  constructor
  · rw [←m,←g,p];exact one_smul _ _
  intro z
  rw [←m,←g.power z,evolution,vecMul_add,vecMul_one,vecMul_smul,map_add,map_smul,p]
  simp [t]

theorem iterate {M:Mat r} (a:v ᵥ* M=v+turn • k) (b:k ᵥ* M=k) (j:ℕ) :
    v ᵥ* M^j=v+turn • ((j:ℂ) • k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,←vecMul_vecMul,ih,add_vecMul,smul_vecMul,smul_vecMul,a,b,
      Nat.cast_succ,add_smul,one_smul,smul_add];abel

def Claims:=∀{r:ℕ} {v k:Vec r} {B:Mat r} {I:Set ℚ},Separate I → 0∈I → Labels I B →
    v ᵥ* power B turn=v+turn • k → k ᵥ* power B turn=k →
    v ᵥ* B=k ∧ ∀z,v ᵥ* power B z=v+z • k
theorem verified : Claims:=@linear

end SharpPeriods.DeligneLinearLog
