module

public import PeriodRelativeBettiScalar.Rational

@[expose] public section

/-!
# Simultaneous bases over the integers, rationals and complex numbers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Scalar

open scoped BigOperators

open CategoryTheory Module Set
open scoped Classical
open Universal (tor clean)

variable (P : TopPair.{0}) (k : ℕ) [Module.Finite ℤ (HZ P k)]

local instance : Module ℤ (clean (HZ P k)) := Submodule.Quotient.module _

theorem generators :
    ∃ (r : ℕ) (B : Basis (Fin r) ℂ (RelativeBetti.H P k)),
      (∀ i, B i ∈ range (RelativeBetti.inc P k)) ∧ (∀ i, B.dualBasis i ∈ lattice P k) := by
  let b := finBasis ℤ (clean (HZ P k))
  obtain ⟨B,hB⟩ := Universal.basis (universal P k) b
  refine ⟨_,B,?_,?_⟩
  · intro i
    obtain ⟨z,hz⟩ := (tor (HZ P k)).mkQ_surjective (b i)
    exact ⟨z,by rw [hB,← hz,Universal.induce_mk]⟩
  intro i x
  let y := (tor (HZ P k)).mkQ x
  refine ⟨b.repr y i,?_⟩
  rw [← Universal.induce_mk (RelativeBetti.inc P k) x]
  change _ = B.dualBasis i (Universal.induce _ y)
  conv_rhs => rw [← b.sum_repr y,map_sum,map_sum]
  simp only [map_smul,← hB,← Int.cast_smul_eq_zsmul ℂ,smul_eq_mul,B.dualBasis_apply_self,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem basis :
    ∃ (r : ℕ) (A : Basis (Fin r) ℚ (rational P k)) (B : Basis (Fin r) ℂ (Cohomology P k)),
      ∀ i, embedding P k (A i) = B i ∧ B i ∈ lattice P k := by
  obtain ⟨r,D,hD,hB⟩ := generators P k
  choose z hz using hD
  let B := D.dualBasis
  choose t ht using fun i => contains P k (hB i)
  let e := embedding P k
  have hi : LinearIndependent ℚ t := by
    refine LinearIndependent.of_comp e ?_
    rw [show e ∘ t = B from funext ht]
    exact B.linearIndependent.restrict_scalars (fun a b h => Rat.cast_injective (α := ℂ) (by simpa using h))
  have hs : ⊤ ≤ Submodule.span ℚ (range t) := by
    intro x _
    let a := fun i => x (inc ℚ P k (z i))
    have he : x = ∑ i, a i • t i := by
      apply injective P k
      rw [map_sum,← B.sum_repr (embedding P k x)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,ht,show B.repr (embedding P k x) i = (a i : ℂ) by
        rw [show B = D.dualBasis from rfl,D.dualBasis_repr,← hz,eval]]
      exact IsScalarTower.algebraMap_smul ℂ (a i) (B i)
    rw [he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  exact ⟨r,Basis.mk hi hs,B,fun i => ⟨by rw [Basis.mk_apply];exact ht i,hB i⟩⟩

end SharpPeriods.RelativeBetti.Scalar
