module

public import PeriodSpecializationInitial.Initial

@[expose] public section

/-!
# Finite generating filtrations with rational Bernstein polynomials
-/

namespace SharpPeriods.SpecializationInitial

open Set Function AlgebraicBundleGrowth SpecializationGraded SpecializationPush SpecializationTails SpecializationCenter SpecializationOperators

set_option autoImplicit false

noncomputable section

/-!
## Arithmetic conic dependence passes to the associated graded
-/

section vCriterion

open scoped Classical
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K (n+1) M)

variable (B : Submodule K M) (hb : SpecializationOperators.Stable (base P K) B)
  (he : Exhaustive (standard P B hb))
include he

theorem criterion (h : Criterion P) : Criterion (standard P B hb).gr := by
  refine (criterion_iff _).mpr fun e => ?_
  obtain ⟨f,k,hf,hk,hi⟩ := (criterion_iff P).mp h e
  let d := Finsupp.weight (R := ℕ) (degree 0 ∘ e)
  obtain ⟨y,hy,hmax⟩ := f.support.exists_max_image d (MvPolynomial.support_nonempty.mpr hf)
  let I := f.support.filter (fun z => d z = d y)
  let g := fun z => MvPolynomial.monomial z (f.coeff z)
  refine ⟨∑ z ∈ I,g z,k,?_,?_,?_⟩
  · intro hz
    have eq := congrArg (fun a : MvPolynomial (Fin (n+2)) K => a.coeff y) hz
    have hym : y ∈ I := Finset.mem_filter.mpr ⟨hy,rfl⟩
    simp only [MvPolynomial.coeff_sum,g,MvPolynomial.coeff_monomial,Finset.sum_ite_eq',ite_eq_left hym,
      AddMonoidAlgebra.coeff_zero] at eq
    exact (MvPolynomial.mem_support_iff.mp hy) eq
  · refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun z hz => ?_
    exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _ (hk (MvPolynomial.mem_support_iff.mp
      (Finset.mem_filter.mp hz).1))
  choose t ht hw using fun z => monomial (degree 0 ∘ e) (f.coeff z) z
  let s := fun z => (t z).rename e
  have hs (A : Finset _) : MvPolynomial.rename e (∑ z ∈ A,g z) = ∑ z ∈ A,(s z).poly := by
    simp only [s,Expr.poly_rename,ht,map_sum,g]
  rw [hs]
  apply initial f.support s d (d y) (fun z _ => rename _ e (hw z)) hmax B hb he
  rw [← hs,← f.as_sum]
  exact hi

variable [CharZero K] [Uncountable K] [IsAlgClosed K]

theorem rational (hp : P.Holonomic) (hc : Criterion P) : (standard P B hb).Rational :=
  (standard P B hb).rational hp (criterion P B hb he hc)

end vCriterion

/-!
## Finite generating filtrations with rational Bernstein polynomials
-/

section vMain

open scoped Classical
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K (n+1) M)

theorem generators (hp : P.Finite) (t : Finset M) :
    ∃ c, t ⊆ c ∧ Exhaustive (generated P c) := by
  obtain ⟨S,⟨s,rfl⟩,he⟩ := hp
  refine ⟨t ∪ s, Finset.subset_union_left,exhaustive (fun U hu hv => top_unique ?_)⟩
  rw [← he]
  exact P.hull_le hu (Submodule.span_le.mpr fun v h => hv v (Finset.mem_union_right _ h))

variable [CharZero K] [Uncountable K] [IsAlgClosed K]

theorem exists_rational (hp : P.Holonomic) (hc : Criterion P) (t : Finset M) :
    ∃ c, t ⊆ c ∧ Exhaustive (generated P c) ∧ (generated P c).Rational := by
  obtain ⟨c,ht,he⟩ := generators P hp.finite t
  exact ⟨c,ht,he,rational P _ _ he hp hc⟩

structure Claims : Prop where
  graded : SpecializationGraded.Claims
  initial : ∀ {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    (P : Weyl K (n+1) M) (B : Submodule K M) (hb : SpecializationOperators.Stable (base P K) B),
    Exhaustive (standard P B hb) → Criterion P → Criterion (standard P B hb).gr
  rational : ∀ {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    (P : Weyl K (n+1) M) [CharZero K] [Uncountable K] [IsAlgClosed K],
    P.Holonomic → Criterion P → ∀ t : Finset M,
      ∃ c, t ⊆ c ∧ Exhaustive (generated P c) ∧ (generated P c).Rational

theorem verified : Claims where
  graded := SpecializationGraded.verified
  initial := @criterion
  rational := @exists_rational

end vMain

end
end SharpPeriods.SpecializationInitial
