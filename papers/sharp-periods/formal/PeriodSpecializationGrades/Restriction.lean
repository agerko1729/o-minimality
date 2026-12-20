module

public import PeriodSpecializationGrades.Subspaces

@[expose] public section

/-!
# Specializing the normal coordinate at one
-/

namespace SharpPeriods.SpecializationGrades

open Set Function AlgebraicBundleGrowth AlgebraicBundleNode SpecializationCanonical SpecializationRoots SpecializationGraded

set_option autoImplicit false

noncomputable section

/-!
## Normal torsion as an arithmetic holonomic tangential module
-/

section gTorsion

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K (n+1) M)

theorem higher (k : ℕ) : P.tail.Invariant ((P.x 0)^k) :=
  fun i => (SpecializationPush.invariant P i).pow_left k

variable [CharZero K] (h : Regular P)
include h
theorem normal : Supported P.tail (P.x 0).ker := by
  let A := SpecializationPush.restriction P
  let he := SpecializationPush.invariant P
  refine ⟨P.tail.invariant_ker _ he,SpecializationPush.restrict_ker P h.criterion he,?_⟩
  obtain ⟨V,C,hV,hA,hC⟩ := h.holonomic
  refine ⟨V.subspace (P.x 0).ker,Tower.stepRate n C,hV.subspace _,P.tail.acts_submodule _ _ (P.base_acts _ hA),?_⟩
  have hx : V.Steps 1 (A.sign • P.action A.x) := fun k v hv =>
    (V.F _).toAddSubgroup.zsmul_mem (hA A.x k v hv) _
  intro k
  rw [V.subspace_size]
  exact Tower.kernel_bound A.bracket hC hx k

theorem torsion (k : ℕ) : Supported P.tail ((P.x 0)^k).ker := by
  induction k with
  | zero =>
    change Supported P.tail (LinearMap.id : Module.End K M).ker
    rw [LinearMap.ker_id]; exact nothing _
  | succ k ih =>
    apply transfer (f := P.x 0) (P.tail.invariant_ker _ (higher P (k+1))) (normal P h) ih
    · exact fun i v _ => DFunLike.congr_fun (SpecializationPush.invariant P i).symm.eq v
    · intro v hv
      rw [pow_succ] at hv
      exact hv
    exact inf_le_right

end gTorsion

/-!
## Specializing the normal coordinate at one
-/

section gFibre

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K (n+1) M)

abbrev displaced := SpecializationEuler.translate P 1
def fiber := (displaced P).tail.quotient ((displaced P).x 0).range
  ((displaced P).tail.invariant_range _ (SpecializationPush.invariant (displaced P)))

def evaluate := ((displaced P).x 0).range.mkQ

theorem horizontal : AlgebraicBundlePush.Linear P.tail (fiber P) (evaluate P) := by
  intro i v
  have he : (displaced P).tail.action i = P.tail.action i := by
    cases i with
    | inl j =>
      exact (SpecializationEuler.coordinate P 1 j.succ).trans (ite_eq_right (Fin.succ_ne_zero _))
    | inr j => exact SpecializationEuler.derivative P 1 j.succ
  rw [fiber,evaluate,Weyl.act_quotient,he]

theorem relation {v : M} (h : evaluate P v = 0) : ∃ w, v = P.x 0 w - w := by
  obtain ⟨w,he⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
  refine ⟨w,?_⟩
  rw [← he,SpecializationEuler.coordinate,ite_eq_left rfl,SpecializationDixmier.value,one_smul]

theorem restriction [CharZero K] (h : Regular P) : Regular (fiber P) := by
  let A := SpecializationEuler.potential P 1
  have hg : Regular (displaced P) := ⟨A.criterion h.criterion,A.holonomic h.holonomic⟩
  exact hg.eliminate (SpecializationPush.restriction _)

end gFibre

end
end SharpPeriods.SpecializationGrades
