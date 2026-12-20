module

public import PeriodRelativeBettiComplex.Comparison
public import PeriodRelativeBettiComplex.Augment

@[expose] public section

/-!
# Interchanging the two simplicial directions of a first-quadrant triple complex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

structure Grid where
  rows : ℕ → Rows
  step : ∀ i, (rows (i+1)).Hom (rows i)
  square : ∀ i j x, (step i).atRow j ((step (i+1)).atRow j x) = 0

namespace Grid

variable (A : Grid)

abbrev outer : Rows := {
  row := fun i => (A.rows i).total
  step := fun i => (A.step i).map
  square := fun i x => funext fun j => A.square i j (x j) }

abbrev column (j : ℕ) : Rows :=
  ⟨fun i => (A.rows i).row j,fun i => (A.step i).atRow j,fun i => A.square i j⟩

abbrev flip : Grid where
  rows := A.column
  step j := ⟨fun i => (A.rows i).step j,fun i x => ((A.step i).law j x).symm⟩
  square i j x := (A.rows j).square i x

theorem d_eq (x : A.outer.V) (i j : ℕ) :
    A.outer.d x i j = (A.step i).atRow j (x (i+1) j) +
      sign i • ((A.rows i).step j (x i (j+1)) + sign j • ((A.rows i).row j).d (x i j)) := rfl

theorem sign_mul_succ (i j : ℕ) : sign (i*(j+1)) = sign (i*j) * sign i := by
  simp [sign,mul_add,pow_add]

theorem sign_succ_mul (i j : ℕ) : sign ((i+1)*j) = sign (i*j) * sign j := by
  simp [sign,add_mul,pow_add]

def turn : Map A.outer.total A.flip.outer.total where
  toLinear := {
    toFun := fun x i j => sign (i*j) • x j i
    map_add' := fun _ _ => funext fun i => funext fun _ => smul_add _ _ _
    map_smul' := fun _ _ => funext fun i => funext fun _ => smul_comm _ _ _ }
  graded {k x} h i j := by
    rw [show k-↑i-↑j = k-↑j-↑i by omega]
    exact Submodule.smul_mem _ _ (h j i)
  commutes x := by
    funext i j
    change (A.rows j).step i (sign ((i+1)*j) • x j (i+1)) +
      sign i • ((A.step j).atRow i (sign (i*(j+1)) • x (j+1) i) +
        sign j • ((A.rows j).row i).d (sign (i*j) • x j i)) = sign (i*j) • A.outer.d x j i
    rw [d_eq,Map.smul,Map.smul,map_smul,sign_mul_succ,sign_succ_mul]
    simp only [smul_add,smul_smul]
    rw [show sign i * (sign (i*j) * sign i) = sign (i*j) by rw [mul_left_comm,sign_sq,mul_one],
      show sign i * (sign j * sign (i*j)) = sign (i*j) * (sign j * sign i) by ac_rfl]
    abel

theorem inverse (x : A.outer.V) : A.flip.turn (A.turn x) = x := by
  funext i j
  change sign (i*j) • sign (j*i) • x i j = _
  rw [mul_comm j i,smul_smul,sign_sq,one_smul]

theorem quasi : A.turn.Quasi := Map.inverse (r := A.flip.turn) A.inverse A.flip.inverse

theorem switch : A.outer.total.Acyclic ↔ A.flip.outer.total.Acyclic := A.quasi.across

theorem columns (h : ∀ j, (A.column j).total.Acyclic) : A.outer.total.Acyclic :=
  A.switch.mpr (A.flip.outer.vanishes h)

end Grid

end SharpPeriods.Hyperdescent
