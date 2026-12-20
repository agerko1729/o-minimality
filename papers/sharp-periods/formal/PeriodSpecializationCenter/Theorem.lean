module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import PeriodSpecializationCenter.Ideal

@[expose] public section

/-!
# Frobenius relations and their single-coordinate tests
-/

namespace SharpPeriods.SpecializationCenter

open AlgebraicBundleGrowth Function

set_option autoImplicit false

noncomputable section

/-!
## Expansion in one selected coordinate
-/

section cDecomp

namespace Expansion

open MvPolynomial
variable {K ι : Type} [Field K] {n : ℕ}

theorem constant (f : MvPolynomial (Fin n) K) :
    finSuccEquiv K n (rename Fin.succ f) = Polynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [rename_C,← algebraMap_eq,(finSuccEquiv K n).commutes]; rfl
  | add _ _ h g => rw [map_add,map_add,map_add,h,g]
  | mul_X _ _ h => rw [map_mul,map_mul,map_mul,h,rename_X,finSuccEquiv_X_succ]

def expand (f : MvPolynomial (Fin (n+1)) K) := finSuccEquiv K n f

variable (f : MvPolynomial (Fin (n+1)) K)

theorem formula :
    f = ∑ i ∈ (expand f).support, rename Fin.succ ((expand f).coeff i) * X 0 ^ i := by
  apply (finSuccEquiv K n).injective
  simp only [map_sum,map_mul,constant,map_pow,finSuccEquiv_X_zero]
  exact Polynomial.as_sum_support_C_mul_X_pow _

theorem mapped (y : ι) (e : Fin n → ι) :
    rename (Fin.cons y e) f = ∑ i ∈ (expand f).support, rename e ((expand f).coeff i) * X y ^ i := by
  conv_lhs => rw [formula f]
  simp only [map_sum,map_mul,map_pow,rename_X,rename_rename,Fin.cons_zero]
  have he : Fin.cons y e ∘ Fin.succ = e := funext fun i => Fin.cons_succ _ _ i
  rw [he]

theorem nonempty (h : f ≠ 0) : (expand f).support.Nonempty :=
  Polynomial.support_nonempty.mpr (fun he => h ((finSuccEquiv K n).injective (he.trans (map_zero _).symm)))

variable {f} {w : Fin (n+1) → ℕ} {k : ℕ} (h : IsWeightedHomogeneous w f k)
include h

theorem total (m : Fin n →₀ ℕ) (i : ℕ) (hm : ((expand f).coeff i).coeff m ≠ 0) :
    i*w 0 + Finsupp.weight (w ∘ Fin.succ) m = k := by
  rw [expand,finSuccEquiv_coeff_coeff] at hm
  have he := h hm
  rw [Finsupp.weight_eq_sum,Fin.sum_univ_succ] at he
  simpa only [Finsupp.weight_eq_sum,comp_apply,Finsupp.cons_zero,Finsupp.cons_succ,smul_eq_mul] using he

theorem homogeneous (i : ℕ) :
    IsWeightedHomogeneous (w ∘ Fin.succ) ((expand f).coeff i) (k-i*w 0) := by
  intro m hm
  have he := total h m i hm
  omega

end Expansion

end cDecomp

/-!
## A scalar coefficient times a single power of the momentum
-/

section cSingle

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K n M}

theorem Criterion.single (h : Criterion P) (i : Fin n) :
    ∃ (s : Expr K (Fin n)) (k : ℕ), s.poly ≠ 0 ∧
      Vanishes P ((s.rename Sum.inl).mul ((Expr.X (.inr i)).pow k)) := by
  let e : Fin (n+1) → Symbol n := Fin.cons (.inr i) Sum.inl
  obtain ⟨f,k,hf,hk,he⟩ := (criterion_iff P).mp h e
  have hdeg (j : ℕ) (hj : j ∈ (Expansion.expand f).support) : j = k := by
    obtain ⟨m,hm⟩ := MvPolynomial.exists_coeff_ne_zero (Polynomial.mem_support_iff.mp hj)
    have hv := Expansion.total hk m j hm
    simpa [Finsupp.weight_eq_sum,weight,e] using hv
  obtain ⟨l,hl⟩ := Expansion.nonempty f hf
  have hmem : k ∈ (Expansion.expand f).support := (hdeg l hl) ▸ hl
  have hs : (Expansion.expand f).support = {k} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem,hdeg⟩
  obtain ⟨s,hs'⟩ := Expr.surjective ((Expansion.expand f).coeff k)
  refine ⟨s,k,hs'.symm ▸ Polynomial.mem_support_iff.mp hmem,(mem_ideal P _).mp ?_⟩
  rw [show e = Fin.cons (.inr i) Sum.inl from rfl,Expansion.mapped,hs,Finset.sum_singleton] at he
  simpa only [Expr.poly,Expr.poly_rename,Expr.poly_pow,hs'] using he

end cSingle

/-!
## Frobenius relations and their single-coordinate tests
-/

section cClaims

structure Claims : Prop where
  polynomial : ∀ (K M : Type) [Field K] [AddCommGroup M] [Module K M] (n : ℕ)
    (P : Weyl K n M) (s : Expr K (Symbol n)), s.poly ∈ ideal P ↔ Vanishes P s
  single : ∀ (K M : Type) [Field K] [AddCommGroup M] [Module K M] (n : ℕ)
    (P : Weyl K n M), Criterion P → ∀ i : Fin n, ∃ (s : Expr K (Fin n)) (k : ℕ),
      s.poly ≠ 0 ∧ Vanishes P ((s.rename Sum.inl).mul ((Expr.X (.inr i)).pow k))

theorem verified : Claims where
  polynomial _ _ _ _ _ _ P s := mem_ideal P s
  single _ _ _ _ _ _ _ h i := h.single i

end cClaims

end
end SharpPeriods.SpecializationCenter
