module

public import PeriodSchmidSplit.Ranges

@[expose] public section

/-!
# Leading eigenvalues on the top and bottom components
-/

noncomputable section

namespace SharpPeriods.SchmidSplit

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}


variable {n : ℕ} {P : Pieces r n} {D A B : Mat r}
namespace System
variable (h : System P D A B)
include h

theorem moves (i : Fin n) : P.E i*invariant P A=invariant P A*P.E i := by
  rw [invariant,mul_sub,sub_mul,mul_add,add_mul,P.right,P.left,P.commutes h.zeroth]

theorem at_piece (i : Fin n) (v : Vec r) (a : ℝ) (t : P.R A *ᵥ (P.E i *ᵥ v)=a • (P.E i *ᵥ v)) :
    P.E i *ᵥ (invariant P A *ᵥ v)=(2*(i.val:ℝ)-a) • (P.E i *ᵥ v) := by
  rw [mulVec_mulVec,h.moves,← mulVec_mulVec,invariant,sub_mulVec,add_mulVec,t,
    mulVec_mulVec,P.left,smul_mulVec,two_mul,sub_smul,add_smul]

theorem forward_end (i : Fin n) {v : Vec r} (k : ℝ) (hv : v∈P.top i.val) (e : A *ᵥ v=k • v) :
    P.E i *ᵥ (invariant P A *ᵥ v)=(2*(i.val:ℝ)-k) • (P.E i *ᵥ v) := by
  have z := P.at_edge h.higher i (fun j q => hv j (by omega))
  apply h.at_piece
  rw [mulVec_mulVec,← P.commutes h.zeroth,← mulVec_mulVec,Pieces.R,sub_mulVec,mulVec_sub,z,sub_zero,e,mulVec_smul]

theorem backward_end (i : Fin n) {v : Vec r} (k : ℝ) (hv : v∈P.bottom (i.val+1)) (e : B *ᵥ v=k • v) :
    P.E i *ᵥ (invariant P A *ᵥ v)=(2*(i.val:ℝ)+k) • (P.E i *ᵥ v) := by
  have z := P.at_edge h.lower i (fun j q => hv j (by omega))
  have d : P.T B *ᵥ (P.E i *ᵥ v)= -k • (P.E i *ᵥ v) := by
    rw [mulVec_mulVec,← P.commutes h.opposite_zero,← mulVec_mulVec,Pieces.T,sub_mulVec,mulVec_sub,z,zero_sub,
      e,mulVec_smul,neg_smul]
  have t : bracket (P.R A) (P.T B)=0 := sub_eq_zero.mpr (sub_eq_zero.mp h.normal.1).symm
  exact (h.at_piece i v (-k) (eigen h.positive h.diag_adjoint t (-k) d)).trans (by rw [sub_neg_eq_add])
end System


end SharpPeriods.SchmidSplit
