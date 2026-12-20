module

public import PeriodWeylKatz.Reduction

@[expose] public section

/-!
# Canceling a polynomial in the generic Frobenius coordinates
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylKatz

open SharpPeriods.Lattice Descent Horizontal.Principal Arithmetic SpecializationCenter AlgebraicBundleGrowth

variable {L M : Type} [Field L] [AddCommGroup M] [Module L M] {n r : ℕ}
  {D : Calculus L (Fin n)} (B : Connection D M) (E : Descent.Basis L M r)
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (P : Weyl K n V)
  (ρ : K →+* L) (u : Fin n → L)

def value (p : ℕ) : Expr K (Fin n) → L
  | .C a => ρ a ^ p
  | .X i => u i ^ p
  | .add a b => value p a + value p b
  | .mul a b => value p a * value p b

theorem value_one (s : Expr K (Fin n)) :
    value ρ u 1 s = MvPolynomial.eval₂Hom ρ u s.poly := by
  induction s <;> simp [value, Expr.poly, *]

variable {T : Subring L} {a b c d : L} {p : ℕ}

def Congruent (T : Subring L) (p : ℕ) (a b : L) : Prop :=
  ∃ x ∈ T, a = b + (p : L) * x

theorem Congruent.refl (a : L) : Congruent T p a a := ⟨0,T.zero_mem,by simp⟩

theorem Congruent.trans (h : Congruent T p a b) (g : Congruent T p b c) : Congruent T p a c := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := g
  exact ⟨y+x,T.add_mem hy hx,by ring⟩

theorem Congruent.add (h : Congruent T p a b) (g : Congruent T p c d) :
    Congruent T p (a+c) (b+d) := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := g
  exact ⟨x+y,T.add_mem hx hy,by ring⟩

theorem Congruent.mul (h : Congruent T p a b) (g : Congruent T p c d)
    (hb : b ∈ T) (hd : d ∈ T) : Congruent T p (a*c) (b*d) := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := g
  exact ⟨b*y + x*(d + (p : L)*y), T.add_mem (T.mul_mem hb hy)
    (T.mul_mem hx (T.add_mem hd (T.mul_mem (natCast_mem T p) hy))), by ring⟩

theorem Congruent.pow_add (hp : p.Prime) (ha : a ∈ T) (hb : b ∈ T) :
    Congruent T p (a^p + b^p) ((a+b)^p) := by
  let x : T := ⟨a,ha⟩
  let y : T := ⟨b,hb⟩
  have h : residue T p (x^p + y^p - (x+y)^p) = 0 := by
    simp only [map_sub,map_add,map_pow]
    simp only [add_pow_prime_eq hp,cast_zero,zero_mul,add_zero,sub_self]
  obtain ⟨z,hz⟩ := (residue_zero ..).mp h
  exact ⟨z,z.property,sub_eq_iff_eq_add'.mp (congrArg Subtype.val hz)⟩

/-- The order of an expression in the position operators has
no effect on the generic scalar after reduction. -/
theorem frobenius (s : Expr K (Fin n)) :
    ∀ᶠ T in Spread.large L, ∀ p : ℕ, p.Prime →
      Congruent T p (value ρ u p s) (value ρ u 1 s ^ p) := by
  induction s with
  | C a => exact .of_forall fun _ _ _ => by simp only [value,pow_one]; exact .refl _
  | X i => exact .of_forall fun _ _ _ => by simp only [value,pow_one]; exact .refl _
  | add a b ia ib =>
    filter_upwards [ia,ib,large_mem (value ρ u 1 a),large_mem (value ρ u 1 b)] with T ha hb ea eb p hp
    exact ((ha p hp).add (hb p hp)).trans (Congruent.pow_add hp ea eb)
  | mul a b ia ib =>
    filter_upwards [ia,ib,large_mem (value ρ u 1 a),large_mem (value ρ u 1 b)] with T ha hb ea eb p hp
    simp only [value,mul_pow]
    exact (ha p hp).mul (hb p hp) (T.pow_mem ea p) (T.pow_mem eb p)

theorem Congruent.cancel {v : M} (h : Congruent T p a (b ^ p)) (hb : b ≠ 0) (hi : b⁻¹ ∈ T)
    (hv : Integral E T v) (ha : Divided E T p (a • v)) : Divided E T p v := by
  obtain ⟨z,hz,ez⟩ := h
  intro j
  obtain ⟨x,hx,ex⟩ := ha j
  rw [map_smul,Pi.smul_apply,smul_eq_mul,ez] at ex
  refine ⟨b⁻¹ ^ p * (x - z * E v j), T.mul_mem (T.pow_mem hi p) (T.sub_mem hx (T.mul_mem hz (hv j))), ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero p hb)
  rw [inv_pow, mul_left_comm (b^p), mul_inv_cancel_left₀ (pow_ne_zero p hb)]
  linear_combination ex

end SharpPeriods.WeylKatz
