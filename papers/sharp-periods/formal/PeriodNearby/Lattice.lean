module

public import PeriodGeometry.FuchsTest
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

/-!
# A logarithmic lattice with rational exponents in a differential module
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Nearby

open scoped BigOperators

open SharpPeriods.Lattice Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def Full (t : R) (P : Submodule R M) : Prop := ∀ x : M, ∃ k : ℕ, t^k • x ∈ P

/-- The algebraic form of regular singularity with rational exponents
for an Euler operator on a punctured trait. -/
def Regular (E : EulerOp R M) : Prop :=
  ∃ (P : Submodule R M) (q : List ℚ), P.FG ∧ Full E.t P ∧ E.Tame P q

theorem increase {t : R} {P : Submodule R M} {x : M} {m k : ℕ} (h : t^m • x ∈ P) (hle : m ≤ k) :
    t^k • x ∈ P := by
  rw [← Nat.sub_add_cancel hle,pow_add,mul_smul]
  exact P.smul_mem _ h

theorem uniform {t : R} {P U : Submodule R M} (hU : U.FG) (h : ∀ x ∈ U, ∃ n : ℕ, t^n • x ∈ P) :
    ∃ k : ℕ, lower U (t^k) ≤ P := by
  obtain ⟨j,x,hx⟩ := fg_iff_exists_fin_generating_family.mp hU
  choose n hn using fun i => h (x i) (hx ▸ subset_span (Set.mem_range_self i))
  let k := Finset.univ.sup n
  refine ⟨k,?_⟩
  rw [lower,map_le_iff_le_comap,← hx,span_le]
  rintro _ ⟨i,rfl⟩
  exact increase (hn i) (Finset.le_sup (f := n) (Finset.mem_univ i))

theorem lower_pow (N : Submodule R M) (t : R) (k l : ℕ) :
    lower (lower N (t^k)) (t^l) = lower N (t^(k+l)) := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change t^l • t^k • x ∈ _
    rw [← mul_smul,← pow_add,add_comm]
    exact lower_mem _ _ hx
  · rintro _ ⟨x,hx,rfl⟩
    change t^(k+l) • x ∈ _
    rw [add_comm k,pow_add,mul_smul]
    exact lower_mem _ _ (lower_mem _ _ hx)

theorem tame_shift {E : EulerOp R M} {P : Submodule R M} {q : List ℚ} (h : E.Tame P q) (n : ℕ) :
    E.Tame (lower P (E.t^n)) (q.map (· + (n:ℚ))) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    change E.op (E.t^n • x) ∈ lower P (E.t^n)
    have he := E.step_pow n 0 x
    simp only [EulerOp.apply_step,map_zero,zero_smul,sub_zero,zero_add] at he
    rw [sub_eq_iff_eq_add] at he
    rw [he]
    exact Submodule.add_mem _ (lower_mem _ _ (h.stable hx)) (Submodule.smul_mem _ _ (lower_mem _ _ hx))
  · rintro _ ⟨x,hx,rfl⟩
    change E.run _ (E.t^n • x) ∈ _
    rw [E.run_pow]
    obtain ⟨y,hy,he⟩ := h.factors hx
    change E.t • y = E.run q x at he
    rw [← he,smul_comm]
    exact lower_mem _ _ (lower_mem _ _ hy)

end SharpPeriods.Nearby
