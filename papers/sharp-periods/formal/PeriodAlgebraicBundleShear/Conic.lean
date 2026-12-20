module

public import PeriodSpecializationDimension.Elimination
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

@[expose] public section

/-! # Polynomial consequences of dependence of the coordinate projections -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleShear

namespace Conic

open MvPolynomial
variable {K A ι τ : Type} [Field K] [CommRing A] [Algebra K A]

/-- In a possibly nonreduced quotient, dependence of every coordinate
projection of a fixed size implies dependence for all polynomials. -/
theorem dependent (f : MvPolynomial ι K →ₐ[K] A) (hf : Surjective f)
    (hn : ∀ e : τ → ι, ∃ q : MvPolynomial τ K, q ≠ 0 ∧ f (rename e q) = 0)
    (v : τ → MvPolynomial ι K) : ∃ q : MvPolynomial τ K, q ≠ 0 ∧ f (aeval v q) = 0 := by
  by_contra! h
  have hi : Injective (f.comp (aeval v)) := (injective_iff_map_eq_zero _).mpr
    (fun q hq => by contrapose! hq; exact h q hq)
  obtain ⟨p,hp,hf'⟩ := SpecializationDimension.prime _ hi
  let _ := hp
  let g := (Ideal.Quotient.mkₐ K p).comp f
  let x := g ∘ X
  have hs : Algebra.adjoin K (range x) = ⊤ := by
    rw [← aeval_range,show aeval x = g from (aeval_unique g).symm,AlgHom.range_eq_top]
    exact Ideal.Quotient.mk_surjective.comp hf
  have : Algebra.IsAlgebraic (Algebra.adjoin K (range x)) (A ⧸ p) := by
    exact ⟨fun y => isAlgebraic_algebraMap (A := A ⧸ p) (⟨y,by simp [hs]⟩ : Algebra.adjoin K (range x))⟩
  obtain ⟨t,ht,htb⟩ := exists_isTranscendenceBasis_subset (R := K) (range x)
  have hα : AlgebraicIndependent K (g ∘ v) :=
    algebraicIndependent_iff_injective_aeval.mpr (by
      change Injective (aeval (fun i => g (v i)))
      rw [← comp_aeval]; exact hf')
  obtain ⟨e⟩ := (Cardinal.le_def τ t).mp
    (hα.cardinalMk_le_trdeg.trans_eq htb.cardinalMk_eq_trdeg.symm)
  choose u hu using fun i => ht (e i).property
  have he : Injective (g.comp (rename u)) := by
    rw [rename_eq_aeval,comp_aeval]
    have hh : (fun i => g ((X ∘ u) i)) = Subtype.val ∘ e := funext hu
    rw [hh]
    exact algebraicIndependent_iff_injective_aeval.mp (htb.1.comp e e.injective)
  obtain ⟨q,hq,hq'⟩ := hn u
  exact hq (he (by simp [g,hq']))

variable {u : τ → ℕ} {w : ι → ℕ} {v : τ → MvPolynomial ι K}

theorem homogeneous (hv : ∀ i, IsWeightedHomogeneous w (v i) (u i))
    {k : ℕ} {q : MvPolynomial τ K} (h : IsWeightedHomogeneous u q k) :
    IsWeightedHomogeneous w (aeval v q) k := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero K w k
  | add _ _ _ _ ha hb => rw [map_add]; exact ha.add hb
  | monomial d a hd =>
    rw [aeval_monomial,← hd,Finsupp.weight_apply]
    exact (IsWeightedHomogeneous.prod d.support _ _ (fun i _ => (hv i).pow (d i))).C_mul a

theorem component (hv : ∀ i, IsWeightedHomogeneous w (v i) (u i)) (k : ℕ)
    (q : MvPolynomial τ K) :
    weightedHomogeneousComponent w k (aeval v q) = aeval v (weightedHomogeneousComponent u k q) := by
  induction q using MvPolynomial.induction_on' with
  | add _ _ ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | monomial d r =>
    have h := isWeightedHomogeneous_monomial u d r rfl
    have h' := homogeneous hv h
    rcases eq_or_ne k (Finsupp.weight u d) with rfl|hne
    · rw [h.weightedHomogeneousComponent_same,h'.weightedHomogeneousComponent_same]
    · rw [h.weightedHomogeneousComponent_ne _ hne,h'.weightedHomogeneousComponent_ne _ hne,map_zero]

end Conic

end SharpPeriods.AlgebraicBundleShear


end

/-! ## Conic elimination for a polynomial change of coordinates -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleShear

namespace Conic

open MvPolynomial
variable {K ι τ : Type} [Field K] {u : τ → ℕ} {w : ι → ℕ}

/-- Only homogeneous relations are kept in the auxiliary ideal. -/
theorem eliminate (I : Ideal (MvPolynomial ι K))
    (h : ∀ e : τ → ι, ∃ (q : MvPolynomial τ K) (k : ℕ),
      q ≠ 0 ∧ IsWeightedHomogeneous (w ∘ e) q k ∧ rename e q ∈ I)
    {v : τ → MvPolynomial ι K} (hv : ∀ i, IsWeightedHomogeneous w (v i) (u i)) :
    ∃ (q : MvPolynomial τ K) (k : ℕ), q ≠ 0 ∧ IsWeightedHomogeneous u q k ∧ aeval v q ∈ I := by
  let S : Set (MvPolynomial ι K) := {q | q ∈ I ∧ ∃ k, IsWeightedHomogeneous w q k}
  let J := Ideal.span S
  have hJ : J ≤ I := Ideal.span_le.mpr (fun _ hq => hq.1)
  let _ := weightedGradedAlgebra K w
  have hg : Ideal.IsHomogeneous (weightedHomogeneousSubmodule K w) J :=
    Ideal.homogeneous_span _ S (fun _ hq => hq.2)
  let f := Ideal.Quotient.mkₐ K J
  have hc (e : τ → ι) : ∃ q : MvPolynomial τ K, q ≠ 0 ∧ f (rename e q) = 0 := by
    obtain ⟨q,k,hq,hw,hI⟩ := h e
    refine ⟨q,hq,Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨hI,k,?_⟩)⟩
    rw [rename_eq_aeval]
    exact homogeneous (fun i => isWeightedHomogeneous_X K w (e i)) hw
  obtain ⟨q,hq,hr⟩ := dependent f Ideal.Quotient.mk_surjective hc v
  have hn : ∃ k, weightedHomogeneousComponent u k q ≠ 0 := by
    by_contra! h'
    exact hq ((finsum_weightedHomogeneousComponent u q).symm.trans (by simp [h']))
  obtain ⟨k,hk⟩ := hn
  refine ⟨_,k,hk,weightedHomogeneousComponent_isWeightedHomogeneous k q,hJ ?_⟩
  rw [← component hv]
  exact weightedHomogeneousComponent_mem_of_mem K w hg (Ideal.Quotient.eq_zero_iff_mem.mp hr) k

end Conic

end SharpPeriods.AlgebraicBundleShear
