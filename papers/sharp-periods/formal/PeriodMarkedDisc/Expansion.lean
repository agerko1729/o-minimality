module

public import PeriodMarkedDisc.Factor

@[expose] public section

/-!
# A common disc for all marked ratios
-/

noncomputable section

namespace SharpPeriods.MarkedDisc

open Set Function Filter MarkedLine MarkedMotion
open RelativeBetti.Monodromy (left punctured parameter translate Lifted periodic)
open scoped Topology
set_option autoImplicit false


abbrev Data (n m : ℕ) := Fin n → Fin m → ℂ → ℂ
abbrev Parts {n m : ℕ} (f : Data n m) := ∀ i j, Factor (f i j)

namespace Parts
variable {n m : ℕ} {f : Data n m} (p : Parts f)

def order : ArrayLog n m := fun i j => (p i j).order
def regular (z : ℂ) : ArrayLog n m := fun i j => (p i j).part z
def log (w : ℂ) : ArrayLog n m := w • p.order+p.regular (Complex.exp w)

def Valid (r : ℝ) : Prop := ∀ (z : punctured r) i j,
  AnalyticAt ℂ (p i j).part z.val ∧ f i j z.val=z.val^(p i j).order * Complex.exp ((p i j).part z.val)

theorem valid : ∀ᶠ r in atBot,p.Valid r := by
  apply small (p:=fun z => ∀ i j,AnalyticAt ℂ (p i j).part z ∧
    f i j z=z^(p i j).order * Complex.exp ((p i j).part z))
  exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
    ((p i j).holomorphic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds).and (p i j).equal

theorem exp {r : ℝ} (h : p.Valid r) (w : left r) (i : Fin n) (j : Fin m) :
    Complex.exp (p.log w.val i j)=f i j (Complex.exp w.val) := by
  change Complex.exp (w.val * ((p i j).order:ℂ)+(p i j).part (Complex.exp w.val))=_
  rw [Complex.exp_add,mul_comm w.val,Complex.exp_int_mul]
  exact (h (parameter r w) i j).2.symm

theorem continuous {r : ℝ} (h : p.Valid r) : Continuous (fun w : left r => p.log w.val) := by
  refine continuous_pi fun i => continuous_pi fun j => continuous_iff_continuousAt.mpr fun w => ?_
  exact (continuousAt_subtype_val.mul continuousAt_const).add
    ((h (parameter r w) i j).1.continuousAt.comp_of_eq
      (Complex.continuous_exp.comp continuous_subtype_val).continuousAt rfl)

theorem deck {r : ℝ} (w : left r) :
    p.log (translate r w).val-p.log w.val=Exponential.turn • p.order := by
  have h := congrArg Subtype.val (periodic r w)
  change Complex.exp (translate r w).val=Complex.exp w.val at h
  rw [log,log,h,show (translate r w).val=w.val+Exponential.turn from rfl,add_smul]
  abel
end Parts

variable {S : Type} [TopologicalSpace S] {n m : ℕ} (F : Family S n m)
variable {r : ℝ} (g : C(punctured r,S))
def Reads (f : Data n m) : Prop :=
  ∀ (z : punctured r) i j,F.ratio i j (g z)=f i j z.val


end SharpPeriods.MarkedDisc
