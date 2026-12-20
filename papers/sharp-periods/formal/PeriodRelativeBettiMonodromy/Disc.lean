module

public import PeriodRelativeBettiMonodromy.Cylinder
public import Mathlib.Analysis.Complex.CoveringMap

@[expose] public section

/-!
# Path lifting from the punctured disc to its logarithmic half-plane
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Monodromy

open scoped BigOperators

open Set CategoryTheory Function Exponential
open scoped Topology

def left (c : ℝ) : Set ℂ := {w | w.re < c}
def punctured (c : ℝ) : Set ℂ := {w | w ≠ 0 ∧ ‖w‖ < Real.exp c}

variable (c : ℝ)

instance : ContractibleSpace (left c) :=
  ((convex_Iio c).linear_preimage Complex.reCLM.toLinearMap).contractibleSpace
    ⟨↑(c-1),show c-1 < c by linarith⟩

def parameter : C(left c,punctured c) where
  toFun w := ⟨Complex.exp w,Complex.exp_ne_zero _,by rw [Complex.norm_exp]; exact Real.exp_lt_exp.mpr w.property⟩
  continuous_toFun := (Complex.continuous_exp.comp continuous_subtype_val).subtype_mk _

theorem advance (w : ℂ) (h : w ∈ left c) : w+turn ∈ left c := by
  change w.re < c at h
  change (w+turn).re < c
  simpa [turn,Complex.mul_re] using h

def translate : C(left c,left c) where
  toFun w := ⟨w.val+turn,advance c _ w.property⟩
  continuous_toFun := (continuous_subtype_val.add continuous_const).subtype_mk _

theorem periodic (w : left c) : parameter c (translate c w) = parameter c w := by
  apply Subtype.ext
  change Complex.exp (w.val+turn) = Complex.exp w.val
  rw [Complex.exp_add,turn,Complex.exp_two_pi_mul_I,mul_one]

theorem step (w : left c) (n : ℕ) : ((translate c)^[n] w).val = w.val + (n:ℂ)*turn := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    change ((translate c)^[n] w).val + turn = _
    rw [ih,Nat.cast_succ,add_mul,one_mul,add_assoc]

theorem jump {v w : left c} (h : parameter c v = parameter c w) :
    ∃ n : ℕ, w = (translate c)^[n] v ∨ v = (translate c)^[n] w := by
  have he : Complex.exp w.val = Complex.exp v.val := congrArg Subtype.val h.symm
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  cases n with
  | ofNat n =>
    refine ⟨n,Or.inl (Subtype.ext ?_)⟩
    rw [step]
    change w.val = v.val + ((n:ℤ):ℂ)*turn at hn
    simpa only [Int.cast_natCast] using hn
  | negSucc n =>
    refine ⟨n+1,Or.inr (Subtype.ext ?_)⟩
    rw [step,hn,Int.cast_negSucc,turn,Nat.cast_add,Nat.cast_one]
    ring

theorem lift {x y : punctured c} (a : Path x y) :
    ∃ u v : left c, Lifted (parameter c) u v a := by
  let p : C(unitInterval,{z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨(a t).val,(a t).property.1⟩,(continuous_subtype_val.comp a.continuous).subtype_mk _⟩
  obtain ⟨q,hq,_⟩ := Complex.isCoveringMap_exp.exists_path_lifts p (Complex.log (a 0).val)
    (Subtype.ext (Complex.exp_log (a 0).property.1).symm)
  have he (t) : Complex.exp (q t) = (a t).val := congrArg Subtype.val (congrFun hq t)
  have h (t) : (q t).re < c := by
    apply Real.exp_lt_exp.mp
    rw [← Complex.norm_exp,he]
    exact (a t).property.2
  let b : C(unitInterval,left c) := ⟨fun t => ⟨q t,h t⟩,q.continuous.subtype_mk _⟩
  exact ⟨b 0,b 1,⟨b,rfl,rfl⟩,fun t => Subtype.ext (he t).symm⟩

end SharpPeriods.RelativeBetti.Monodromy
