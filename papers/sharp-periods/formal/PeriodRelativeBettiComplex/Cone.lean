module

public import PeriodRelativeBettiComplex.Rows

@[expose] public section

/-!
# The augmented total complex as a mapping cone
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

namespace Rows

variable (R : Rows) (x : (R.row 0).V) (v : R.tail.V)

def pack : R.V
  | 0 => x
  | i+1 => sign i • v i

@[simp] theorem pack_zero : R.pack 0 0 = 0 := by
  funext i
  cases i <;> simp [pack]

theorem pack_inj {y : (R.row 0).V} {w : R.tail.V} (h : R.pack x v = R.pack y w) : x = y ∧ v = w := by
  refine ⟨congr_fun h 0,funext fun i => ?_⟩
  have e : sign i • v i = sign i • w i := congr_fun h (i+1)
  simpa only [smul_smul,sign_sq,one_smul] using congrArg (sign i • ·) e

theorem pack_d : R.d (R.pack x v) = R.pack (R.augment v + (R.row 0).d x) (-R.tail.d v) := by
  funext i
  cases i with
  | zero =>
    change R.step 0 (sign 0 • v 0) + sign 0 • (R.row 0).d x = R.step 0 (v 0) + (R.row 0).d x
    simp
  | succ i =>
    change R.step (i+1) (sign (i+1) • v (i+1)) + sign (i+1) • (R.row (i+1)).d (sign i • v i) =
      sign i • -(R.step (i+1) (v (i+1)) + sign i • (R.row (i+1)).d (v i))
    rw [Map.smul,map_smul,sign_next,neg_smul,neg_smul,smul_neg,smul_add,neg_add]

theorem pack_grade {k : ℤ} (hx : x ∈ (R.row 0).grade k) (hv : v ∈ R.tail.grade (k-1)) :
    R.pack x v ∈ R.grade k := by
  intro i
  cases i with
  | zero => simpa [pack] using hx
  | succ i =>
    change sign i • v i ∈ (R.row (i+1)).grade (k-↑(i+1))
    rw [show k-↑(i+1) = k-1-i by omega]
    exact Submodule.smul_mem _ _ (hv i)

theorem unpack {k : ℤ} {a : R.V} (h : a ∈ R.grade k) :
    ∃ x ∈ (R.row 0).grade k, ∃ v ∈ R.tail.grade (k-1), R.pack x v = a := by
  let v : R.tail.V := fun i => sign i • a (i+1)
  refine ⟨a 0,by simpa using h 0,v,?_,?_⟩
  · intro i
    rw [show k-1-i = k-↑(i+1) by omega]
    exact Submodule.smul_mem _ _ (h _)
  funext i
  cases i <;> simp [pack,v,smul_smul]

theorem equations {k : ℤ} (h : R.total.Acyclic) (hx : x ∈ (R.row 0).grade k)
    (hv : v ∈ R.tail.total.cycles (k-1)) (he : R.augment v + (R.row 0).d x = 0) :
    ∃ y ∈ (R.row 0).grade (k+1), ∃ w ∈ R.tail.grade k, R.augment w + (R.row 0).d y = x ∧ -R.tail.d w = v := by
  have hz : R.d (R.pack x v) = 0 := by rw [pack_d,he,show R.tail.d v = 0 from hv.2,neg_zero,pack_zero]
  obtain ⟨a,ha,hd⟩ := h k ⟨R.pack_grade x v hx hv.1,hz⟩
  obtain ⟨y,hy,w,hw,rfl⟩ := R.unpack ha
  rw [add_sub_cancel_right] at hw
  exact ⟨y,hy,w,hw,R.pack_inj _ _ ((R.pack_d _ _).symm.trans hd)⟩

end Rows

end SharpPeriods.Hyperdescent
