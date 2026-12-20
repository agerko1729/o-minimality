module

public import PeriodAlgebraicBundleShear.Residue
public import PeriodAlgebraicBundleShear.Phase
public import PeriodAlgebraicBundleGrowth.FirstOrder

@[expose] public section

/-! # Polynomial potentials of degree one in the normal momenta -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleShear

open AlgebraicBundleGrowth SpecializationCenter MvPolynomial

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K n M)

abbrev Poly (K : Type) (n : ℕ) [Field K] := MvPolynomial (Fin n) K

/-- True marks the directions normal to the graph. -/
abbrev Pattern (n : ℕ) := Fin n → Bool
namespace Pattern
variable (B : Pattern n)

def chosen (i : Fin n) : Symbol n := if B i then .inr i else .inl i

theorem injective : Injective B.chosen :=
  LeftInverse.injective (g := Sum.elim id id) fun i => by simp [chosen]; split <;> rfl

theorem comm : Commuting P B.chosen := by
  intro i j
  have hx (i j : Fin n) (h : i ≠ j) : Commute (P.d i) (P.x j) :=
    sub_eq_zero.mp ((P.dx i j).trans (ite_eq_right h))
  rcases eq_or_ne i j with rfl|hne
  · exact .refl _
  unfold chosen
  split <;> split
  · exact P.dd i j
  · exact hx i j hne
  · exact (hx j i hne.symm).symm
  · exact P.xx i j

def mass := weight ∘ B.chosen

theorem dual_rule (i : Fin n) (p : Poly K n) :
    Tower.bracket (P.dual (B.chosen i)) (evaluate (B.comm P) p) =
      evaluate (B.comm P) (pderiv i p) := by
  let φ := evaluate (B.comm P)
  let D := P.dual (B.chosen i)
  have hx (j : Fin n) : Tower.bracket D (φ (X j)) = φ (pderiv i (X j)) := by
    rw [show φ (X j) = P.action (B.chosen j) from evaluate_X _ _,P.coordinates]
    by_cases h : i = j <;> simp [h,B.injective.eq_iff,pderiv_X,eq_comm]
  change Tower.bracket D (φ p) = φ (pderiv i p)
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [pderiv_C,map_zero,← MvPolynomial.algebraMap_eq,φ.commutes]
    exact Tower.bracket_zero (Algebra.commutes _ _).symm
  | add p q ih ih' => rw [map_add,map_add,ih,ih',map_add,map_add]
  | mul_X p j ih => rw [map_mul,Tower.bracket_mul,ih,hx,pderiv_mul,map_add,map_mul,map_mul]

theorem derivative {p : Poly K n} {w : Fin n → ℕ} {j k : ℕ}
    (h : IsWeightedHomogeneous w p k) (i : Fin n) (hi : j + w i = k) :
    IsWeightedHomogeneous w (pderiv i p) j := by
  intro m hm
  rw [coeff_pderiv] at hm
  have hh := h (left_ne_zero_of_mul hm)
  rw [map_add,Finsupp.weight_single,one_smul,← hi] at hh
  exact Nat.add_right_cancel hh

def correction (p : Poly K n) : Symbol n → Poly K n :=
  Sum.elim (fun i => if B i then -pderiv i p else 0) (fun i => if B i then 0 else pderiv i p)

def shear (p : Poly K n) (h : IsWeightedHomogeneous B.mass p 1) : Shear P B.chosen where
  comm := B.comm P
  potential := p
  correction := B.correction p
  formula j := by
    have hh (i : Fin n) := B.dual_rule P i p
    have hz (i : Fin n) : Tower.bracket (P.action (B.chosen i)) (evaluate (B.comm P) p) = 0 := by
      rw [← evaluate_X (B.comm P)]
      exact Tower.bracket_zero (evaluate_commute _ _ _)
    change Tower.bracket _ _ = _
    rcases j with i|i
    · by_cases hi : B i = true
      · have hh' := hh i
        simp only [chosen,hi,↓reduceIte,Weyl.dual,Sum.elim_inr,Pi.neg_apply] at hh'
        simp only [correction,hi,↓reduceIte,Sum.elim_inl,map_neg,← hh']
        change _ - _ = -((-P.x i)*_ - _*(-P.x i))
        rw [neg_mul,mul_neg,neg_sub_neg,neg_sub]; rfl
      · simpa [correction,chosen,hi] using hz i
    · by_cases hi : B i = true
      · simpa [correction,chosen,hi] using hz i
      · simpa [correction,Weyl.action,Weyl.dual,chosen,hi] using hh i
  homogeneous j := by
    rcases j with i|i
    · change IsWeightedHomogeneous B.mass (if B i then -pderiv i p else 0) 0
      split
      · exact (derivative h i (by simp [mass,chosen,weight, *])).neg
      · exact isWeightedHomogeneous_zero K _ _
    · change IsWeightedHomogeneous B.mass (if B i then 0 else pderiv i p) 1
      split
      · exact isWeightedHomogeneous_zero K _ _
      · exact derivative h i (by simp [mass,chosen,weight, *])

end Pattern

end SharpPeriods.AlgebraicBundleShear


end

/-! ## Polynomial transformations preserve polynomial growth -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleShear

open AlgebraicBundleGrowth SpecializationCenter
variable {K M ι : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    {P Q : Weyl K n M} {V : Tower K M}

theorem steps (h : V.Acts P.action) (s : Expr K (Symbol n)) : ∃ d, V.Steps d (s.op P.action 1) := by
  induction s with
  | C a => exact ⟨0,fun k v hv => (V.F k).smul_mem _ hv⟩
  | X i => exact ⟨1,by simpa [Expr.op] using h i⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨m,hm⟩ := h₁
    obtain ⟨l,hl⟩ := h₂
    exact ⟨m+l,fun k v hv => (V.F _).add_mem (hm.mono (Nat.le_add_right _ _) k v hv)
      (hl.mono (Nat.le_add_left _ _) k v hv)⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨m,hm⟩ := h₁
    obtain ⟨l,hl⟩ := h₂
    exact ⟨_,hm.mul hl⟩

theorem change_growth (h : P.Holonomic)
    (f : Symbol n → Expr K (Symbol n)) (hf : ∀ i, Q.action i = (f i).op P.action 1) : Q.Holonomic := by
  obtain ⟨V,C,he,ha,hb⟩ := h
  choose k hk using fun i => steps ha (f i)
  let d := Finset.univ.sup k
  have hd (i) : V.Steps d (Q.action i) := by rw [hf]; exact (hk i).mono (Finset.le_sup (Finset.mem_univ _))
  refine ⟨Polynomials.scaled V d,C*(d+1)^n,?_,?_,?_⟩
  · intro v
    obtain ⟨t,ht⟩ := he v
    exact ⟨t,V.mono (Nat.le_mul_of_pos_right t (Nat.succ_pos d)) ht⟩
  · intro i t v hv
    apply V.mono (show t*(d+1)+d ≤ (t+1)*(d+1) by rw [Nat.succ_mul]; omega)
    exact hd i _ v hv
  intro t
  have hw : t*(d+1)+1 ≤ (d+1)*(t+1) := by rw [Nat.mul_comm (d+1),Nat.succ_mul]; omega
  rw [mul_assoc,← mul_pow]
  exact (hb _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _))

theorem Shear.holonomic {e : ι → Symbol n} (S : Shear P e) (h : P.Holonomic) : S.weyl.Holonomic := by
  apply change_growth h S.variable'
  intro i
  simp only [Shear.action_eq,Shear.variable',Expr.op,pow_one]


end SharpPeriods.AlgebraicBundleShear
