module

public import PeriodBundle.Extension

@[expose] public section

/-!
# Meromorphic changes of basis
-/

namespace SharpPeriods.Bundle

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Rational expressions regular on a prescribed stratum
-/

section Rat

open Matrix Exponential SharpLN.LN Boxes AlgebraicChart Horizontal MvPolynomial

variable {m n a r l : ℕ} {I : Type*}

/-- A representative with one denominator that is nowhere zero
on the indicated part of the affine chart. -/
def Rational (U : Set (Space m)) (f : Space m → ℂ) :=
  ∃ q : Fraction m, ∀ x ∈ U, q.regular x ∧ q.value x = f x

namespace Rational

variable {U : Set (Space m)} {f g : Space m → ℂ}

theorem poly (p : CPoly m) : Rational U (fun x => eval x p) :=
  ⟨⟨p,1⟩,fun _ _ => by simp [Fraction.regular,Fraction.value]⟩

theorem const (c : ℂ) : Rational U (fun _ => c) := by simpa only [eval_C] using poly (U := U) (C c)

theorem add (h : Rational U f) (k : Rational U g) : Rational U (fun y => f y + g y) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨⟨p.num*q.den + p.den*q.num,p.den*q.den⟩,fun x hx => ?_⟩
  dsimp only
  rw [← (hp x hx).2,← (hq x hx).2]
  simp only [Fraction.regular,Fraction.value,map_mul,map_add]
  exact ⟨mul_ne_zero (hp x hx).1 (hq x hx).1,(div_add_div _ _ (hp x hx).1 (hq x hx).1).symm⟩

theorem mul (h : Rational U f) (k : Rational U g) : Rational U (fun y => f y * g y) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨⟨p.num*q.num,p.den*q.den⟩,fun x hx => ?_⟩
  dsimp only
  rw [← (hp x hx).2,← (hq x hx).2]
  simp only [Fraction.regular,Fraction.value,map_mul]
  exact ⟨mul_ne_zero (hp x hx).1 (hq x hx).1,(div_mul_div_comm ..).symm⟩

theorem inv (h : Rational U f) (hn : ∀ x ∈ U, f x ≠ 0) : Rational U (fun x => (f x)⁻¹) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨⟨p.den,p.num⟩,fun x hx => ?_⟩
  have he := (hp x hx).2
  have hh := hn x hx
  dsimp only
  rw [← he] at hh ⊢
  simp only [Fraction.regular,Fraction.value,inv_div]
  exact ⟨fun hz => hh (by simp [Fraction.value,hz]),True.intro⟩

theorem sum [Fintype I] {f : I → Space m → ℂ} (hf : ∀ i, Rational U (f i)) : Rational U (fun x => ∑ i, f i x) := by
  classical
  suffices ∀ s : Finset I, Rational U (fun x => ∑ i ∈ s, f i x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (U := U) 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

theorem product [Fintype I] {f : I → Space m → ℂ} (hf : ∀ i, Rational U (f i)) : Rational U (fun x => ∏ i, f i x) := by
  classical
  suffices ∀ s : Finset I, Rational U (fun x => ∏ i ∈ s, f i x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const (U := U) 1
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (hf i).mul ih

theorem det {A : Space m → Mat r} (ha : ∀ i j, Rational U (fun x => A x i j)) :
    Rational U (fun x => (A x).det) := by
  simp only [Matrix.det_apply']
  exact sum fun s => (const _).mul (product fun i => ha (s i) i)

theorem adjugate {A : Space m → Mat r} (ha : ∀ i j, Rational U (fun x => A x i j)) (t q : Fin r) :
    Rational U (fun x => (A x).adjugate t q) := by
  simp only [Matrix.adjugate_apply]
  apply det
  intro i j
  by_cases h : i = q
  · simp only [h,Matrix.updateRow_self]; exact const _
  · simp only [Matrix.updateRow_ne h]; exact ha i j

end Rational

end Rat

/-!
## Meromorphic changes of basis
-/

section Basis

open Matrix Exponential SharpLN.LN Boxes AlgebraicChart Horizontal MvPolynomial

variable {m n a r : ℕ}

theorem inverse_exists (U : Set (Space m)) (q : Fin r → Fin r → Fraction m)
    (hq : ∀ x ∈ U, ∀ i j, (q i j).regular x) (hi : ∀ x ∈ U, (values q x).det ≠ 0) :
    ∃ p : Fin r → Fin r → Fraction m, (∀ x ∈ U, ∀ i j, (p i j).regular x) ∧
      ∀ x ∈ U, values p x * values q x = 1 := by
  have hv (i j) : Rational U (fun x => values q x i j) := ⟨q i j,fun x hx => ⟨hq x hx i j,rfl⟩⟩
  have hj (i j) := ((Rational.det hv).inv hi).mul (Rational.adjugate hv i j)
  choose p hp using hj
  refine ⟨p,fun x hx i j => (hp i j x hx).1,fun x hx => ?_⟩
  have he : values p x = (values q x).det⁻¹ • (values q x).adjugate := by
    ext i j; exact (hp i j x hx).2
  rw [he,Matrix.smul_mul,Matrix.adjugate_mul,smul_smul,inv_mul_cancel₀ (hi x hx),one_smul]

variable {A : Affine n a} (B : Connection A r)

/-- A square frame of the logarithmic extension. Its determinant may
vanish at the divisor. The extended matrices themselves have no pole. -/
structure Frame where
  rows : Fin r → Fin r → Fraction (n+a)
  left : Fin n → Fin r → Fin r → Fraction (n+a)
  regular : ∀ x ∈ A.good, ∀ i j, (rows i j).regular x
  basis : ∀ x ∈ A.good, (values rows x).det ≠ 0
  extended : ∀ x ∈ A.part, ∀ i j k, (left i j k).regular x
  compatible : ∀ x ∈ A.good, ∀ i, A.rowDerivative rows i x + values rows x * B.left i x =
    values (left i) x * values rows x

namespace Frame

variable {B} (F : Frame B)

def extension : Extension B r where
  rows := F.rows
  recover := (inverse_exists _ F.rows F.regular F.basis).choose
  left := F.left
  regular := F.regular
  recover_regular := (inverse_exists _ F.rows F.regular F.basis).choose_spec.1
  extended := F.extended
  inverse := (inverse_exists _ F.rows F.regular F.basis).choose_spec.2
  compatible := F.compatible

theorem quasi (h : ∀ x ∈ A.part, ∀ i, A.u x i = 0 → RationalSpectrum (values (F.left i) x)) : B.Quasi :=
  F.extension.quasi_of_rational h

end Frame

end Basis

end
end SharpPeriods.Bundle
