module

public import PeriodRelativeBettiComplex.Rows

@[expose] public section

/-!
# A contracting homotopy in one simplicial direction
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

namespace Rows

variable (R : Rows) (s : ∀ i, Map (R.row i) (R.row (i+1)))

def raise (x : R.V) : R.V
  | 0 => 0
  | i+1 => s i (x i)

theorem raise_grade {k : ℤ} {x : R.V} (h : x ∈ R.grade k) : R.raise s x ∈ R.grade (k+1) := by
  intro i
  cases i with
  | zero => exact Submodule.zero_mem _
  | succ i =>
    rw [show k+1-↑(i+1) = k-↑i by omega]
    exact (s i).graded (h i)

def cross (i : ℕ) : (R.row i).V → (R.row i).V := match i with
  | 0 => fun x => R.step 0 (s 0 x)
  | i+1 => fun x => R.step (i+1) (s (i+1) x) + s i (R.step i x)

theorem raise_identity (x : R.V) (i : ℕ) :
    R.d (R.raise s x) i + R.raise s (R.d x) i = R.cross s i (x i) := by
  cases i with
  | zero => simp [d_eq,raise,cross]
  | succ i =>
    simp only [d_eq,raise,cross,Map.add,Map.smul,Map.commutes,sign_next,neg_smul]
    abel

theorem raise_cycles {k : ℤ} {x : R.V} (h : x ∈ R.total.cycles k) :
    (fun i => R.cross s i (x i)) ∈ R.total.bounds k := by
  refine ⟨R.raise s x,R.raise_grade _ h.1,funext fun i => ?_⟩
  have hz : R.d x = 0 := h.2
  have he : R.raise s (R.d x) i = 0 := by cases i <;> simp [raise,hz]
  exact (add_zero _).symm.trans (he ▸ R.raise_identity s x i)

theorem contract (h : ∀ i x, R.cross s i x = x) : R.total.Acyclic := by
  intro k z hz
  simpa only [h] using R.raise_cycles s hz

end Rows

end SharpPeriods.Hyperdescent
