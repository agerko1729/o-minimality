module

public import PeriodCurveComparison.Exact

@[expose] public section

/-!
# The space of attainable differences of primitives
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

open AlgebraicBundleLine (Cut)
variable {s : Finset ℂ} (C : Cut s) {r : ℕ}
variable {A : ℂ → Mat r} {b : ℂ → Vector r}
variable {x y : ℂ → Vector r} {U : Set ℂ}
open Matrix

theorem Rational.zero : Rational s (0 : ℂ → Vector r) := fun _ => Regular.const _ 0
theorem Rational.add {a : ℂ → Vector r} (ha : Rational s a) (hb : Rational s b) : Rational s (a+b) :=
  fun i => (ha i).add (hb i)
theorem Rational.smul (hb : Rational s b) (c : ℂ) : Rational s (c • b) :=
  fun i => (Regular.const s c).mul (hb i)

theorem Solves.zero : Solves A U 0 0 := by
  intro z _
  simp only [Pi.zero_apply,zero_vecMul,sub_self]
  exact hasDerivAt_const _ _

theorem Solves.add {a : ℂ → Vector r} (hx : Solves A U a x) (hy : Solves A U b y) :
    Solves A U (a+b) (x+y) := by
  intro z hz
  simp only [Pi.add_apply,add_vecMul]
  exact ((hx z hz).add (hy z hz)).congr_deriv (by abel)

theorem Solves.smul (h : Solves A U b y) (c : ℂ) : Solves A U (c • b) (c • y) := by
  intro z hz
  simp only [Pi.smul_apply,smul_vecMul,← smul_sub]
  exact (h z hz).const_smul c

theorem Solves.pair (h : Solves A U b x) (hy : Column A U y) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun t => x t ⬝ᵥ y t) (b z ⬝ᵥ y z) z := by
  apply (HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) =>
    (hasDerivAt_pi.mp (h z hz) i).fun_mul (hasDerivAt_pi.mp (hy z hz) i))).congr_deriv
  rw [Finset.sum_add_distrib]
  change (b z - x z ᵥ* A z) ⬝ᵥ y z + x z ⬝ᵥ (A z *ᵥ y z) = _
  rw [sub_dotProduct,dotProduct_mulVec,sub_add_cancel]

abbrev Data (s : Finset ℂ) (r : ℕ) := Fin (s.card+1) → Vector r

def differences (A : ℂ → Mat r) : Submodule ℂ (Data s r) where
  carrier := {v | ∃ b x y, Rational s b ∧ Solves A (C.U true) b x ∧ Solves A (C.U false) b y ∧
    ∀ i, x (C.sample i) - y (C.sample i) = v i}
  zero_mem' := ⟨0,0,0,Rational.zero,Solves.zero,Solves.zero,fun _ => sub_self _⟩
  add_mem' := by
    rintro _ _ ⟨b,x,y,hb,hx,hy,e⟩ ⟨d,t,u,hd,ht,hu,f⟩
    refine ⟨_,_,_,hb.add hd,hx.add ht,hy.add hu,fun i => ?_⟩
    simp only [Pi.add_apply,← e,← f]
    abel
  smul_mem' := by
    rintro c _ ⟨b,x,y,hb,hx,hy,e⟩
    refine ⟨_,_,_,hb.smul c,hx.smul c,hy.smul c,fun i => ?_⟩
    simp only [Pi.smul_apply,← smul_sub,e]

end SharpPeriods.CurveComparison
