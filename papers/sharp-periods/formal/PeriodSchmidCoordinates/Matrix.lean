module

public import PeriodSchmidCoordinates.Choose

@[expose] public section

/-!
# The induced action and all powers in lifted coordinates
-/

noncomputable section

namespace SharpPeriods.SchmidCoordinates

open Set Function Module Matrix
open Exponential (Mat)
open Hodge (Vec)
open SchmidScale (weight)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V] {r : ℕ}
  {L U : Submodule ℂ V} {M : ℤ → Submodule ℂ V}


namespace Frame
variable (B : Frame L U r) (A : End ℂ V)
  (l : MapsTo A L L) (u : MapsTo A U U)

def matrix : Mat r := LinearMap.toMatrix' (B.q.comp (A.comp B.s))

theorem matrix_apply (v) : B.matrix A *ᵥ v=B.q (A (B.s v)) :=
  LinearMap.toMatrix'_mulVec _ _

include l in
theorem acts {v : V} (h : v∈U) : B.matrix A *ᵥ B.q v=B.q (A v) := by
  rw [matrix_apply]
  have t := B.kills (l (B.residue h))
  rw [map_sub,map_sub,sub_eq_zero] at t
  exact t.symm

theorem stable (j : ℕ) {v : V} (h : v∈U) (u : MapsTo A U U) : (A^j) v∈U := by
  induction j with
  | zero => simpa
  | succ j ih => rw [pow_succ',End.mul_apply];exact u ih

include l u in
theorem powers (j : ℕ) {v : V} (h : v∈U) : B.matrix A ^ j *ᵥ B.q v=B.q ((A^j) v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ',End.mul_apply,← mulVec_mulVec,ih,B.acts A l (stable A j h u)]

include l u in
theorem nil_index {j : ℕ} (t : A^j=0) : B.matrix A ^ j=0 := by
  apply mulVec_injective
  funext x
  rw [← B.right x,B.powers A l u _ (B.mem _),t,LinearMap.zero_apply,map_zero,zero_mulVec]

theorem matrix_smul (a : ℂ) : B.matrix (a • A)=a • B.matrix A := by
  apply mulVec_injective
  funext x
  rw [matrix_apply,LinearMap.smul_apply,map_smul,smul_mulVec,matrix_apply]

include l u in
theorem lowers {X Y : Submodule ℂ V} (p : MapsTo A X Y) :
    B.layer X ≤ (B.layer Y).comap (B.matrix A).mulVecLin := by
  rintro _ ⟨x,⟨hx,h⟩,rfl⟩
  exact ⟨A x,⟨u hx,p h⟩,(B.acts A l hx).symm⟩
end Frame

theorem mulVec_power (N : Mat r) (j : ℕ) (v : Vec r) : (N.mulVecLin^j) v=N^j *ᵥ v := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',pow_succ',End.mul_apply,ih,← mulVec_mulVec];rfl


end SharpPeriods.SchmidCoordinates
