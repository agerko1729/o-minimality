module

public import PeriodAlgebraicBundleShear.Potential

@[expose] public section

/-! # The polynomial module for a coordinate subspace -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleShear

open AlgebraicBundleGrowth MvPolynomial
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}

namespace Pattern

variable (B : Pattern n) (P : Weyl K n M)

def fourier : Weyl K n M where
  x i := if B i then -P.d i else P.x i
  d i := if B i then P.x i else P.d i
  xx i j := by
    rcases eq_or_ne i j with rfl|h
    · exact .refl _
    split <;> split
    · exact ((P.dd _ _).neg_left).neg_right
    · exact (show Commute (P.d i) (P.x j) from sub_eq_zero.mp ((P.dx _ _).trans (ite_eq_right h))).neg_left
    · exact (show Commute (P.d j) (P.x i) from sub_eq_zero.mp ((P.dx _ _).trans (ite_eq_right h.symm))).neg_left.symm
    · exact P.xx _ _
  dd i j := by
    have hb := (Pattern.comm P (fun i => !(B i))) i j
    by_cases hi : B i = true <;> by_cases hj : B j = true <;>
      simpa [chosen,Weyl.action,hi,hj] using hb
  dx i j := by
    split <;> split
    · have hh : Tower.bracket (P.x i) (-P.d j) = Tower.bracket (P.d j) (P.x i) := by
        change P.x i * (-P.d j) - (-P.d j)*P.x i = P.d j*P.x i - P.x i*P.d j
        rw [neg_mul,mul_neg,neg_sub_neg]
      rw [hh,P.dx]
      simp [eq_comm]
    · rename_i hi hj
      have he : i ≠ j := fun e => hj (e ▸ hi)
      rw [ite_eq_right he,Tower.bracket_zero (P.xx _ _)]
    · rename_i hi hj
      have he : i ≠ j := fun e => hi (e ▸ hj)
      rw [ite_eq_right he,Tower.bracket_zero (P.dd _ _).neg_right]
    · exact P.dx _ _

theorem fourier_holonomic (h : P.Holonomic) : (B.fourier P).Holonomic := by
  obtain ⟨V,C,hv,ha,hc⟩ := h
  refine ⟨V,C,hv,?_,hc⟩
  rintro (i|i)
  · change V.Steps 1 (if B i then -P.d i else P.x i)
    split
    · exact (ha (.inr i)).neg
    · exact ha (.inl i)
  · change V.Steps 1 (if B i then P.x i else P.d i)
    split
    · exact ha (.inl i)
    · exact ha (.inr i)

end Pattern

namespace Delta
variable (K n)

def standard : Weyl K n (Poly K n) where
  x i := Polynomials.mult K (X i : Poly K n)
  d i := (pderiv i).toLinearMap
  xx i j := LinearMap.ext fun v => mul_left_comm _ _ v
  dd i j := LinearMap.ext fun v => pderiv_comm i j v
  dx i j := LinearMap.ext fun v => by
    change pderiv i (X j * v) - X j * pderiv i v = _
    rw [pderiv_mul,add_sub_cancel_right]
    by_cases h : i = j <;> simp [h]

variable {n}
theorem standard_holonomic : (standard K n).Holonomic := by
  apply Polynomials.of_finite (standard K n) (AlgHom.id K _) (RingHom.Finite.of_surjective _ surjective_id) le_rfl
  rintro (i|i) a b
  · have ha : Commute ((standard K n).x i) (Polynomials.mult K a) :=
      LinearMap.ext fun v => mul_left_comm _ _ v
    change Commute (Tower.bracket ((standard K n).x i) _) _
    rw [Tower.bracket_zero ha]
    exact Commute.zero_left _
  have ha : Tower.bracket ((standard K n).d i) (Polynomials.mult K a) = Polynomials.mult K (pderiv i a) :=
    LinearMap.ext fun v => by
      change pderiv i (a * v) - a * pderiv i v = pderiv i a * v
      rw [pderiv_mul,add_sub_cancel_right]
  change Commute (Tower.bracket ((standard K n).d i) _) _
  rw [ha]
  exact LinearMap.ext fun v => mul_left_comm _ _ v

def space (B : Pattern n) := B.fourier (standard K n)

theorem holonomic (B : Pattern n) : (space K B).Holonomic := B.fourier_holonomic _ (standard_holonomic K)

end Delta

end SharpPeriods.AlgebraicBundleShear


end

/-! ## Local nilpotence and the initial integral criterion -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleShear

open AlgebraicBundleGrowth MvPolynomial SpecializationCenter
namespace Delta

variable {K M τ : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}

def LocallyNil (D : Module.End K M) := ∀ v, ∀ᶠ p : ℕ in Filter.atTop, (D^p) v = 0

theorem LocallyNil.neg {D : Module.End K M} (h : LocallyNil D) : LocallyNil (-D) := by
  intro v
  exact (h v).mono fun p hh => by rw [neg_pow,Module.End.mul_apply,hh,map_zero]

theorem nil (i : Fin n) : LocallyNil ((standard K n).d i) := by
  intro v
  let D := (standard K n).d i
  have hh (k : ℕ) (m : Fin n →₀ ℕ) (h : ((D^k) v).coeff m ≠ 0) : k+m i ≤ degreeOf i v := by
    induction k generalizing m with
    | zero =>
      rw [pow_zero,Module.End.one_apply] at h
      exact (Nat.zero_add _).le.trans (le_degreeOf_of_mem_support i (mem_support_iff.mpr h))
    | succ k ih =>
      rw [pow_succ',Module.End.mul_apply] at h
      change (pderiv i ((D^k) v)).coeff m ≠ 0 at h
      rw [coeff_pderiv] at h
      have ht := ih _ (left_ne_zero_of_mul h)
      simp only [Finsupp.add_apply,Finsupp.single_eq_same] at ht
      omega
  filter_upwards [Filter.eventually_gt_atTop (degreeOf i v)] with p hp
  apply MvPolynomial.ext
  intro m
  change _ = (0 : K)
  by_contra he
  have ht := hh p m he
  omega

theorem opposite (B : Pattern n) (i : Symbol n) (h : i ∉ range B.chosen) :
    LocallyNil ((space K B).action i) := by
  rcases i with i|i
  · have hi : B i = true := by
      by_contra hh
      exact h ⟨i,by simp [Pattern.chosen,hh]⟩
    simpa [space,Pattern.fourier,Weyl.action,hi] using (nil (K := K) i).neg
  · have hi : B i ≠ true := fun he => h ⟨i,by simp [Pattern.chosen,he]⟩
    simpa [space,Pattern.fourier,Weyl.action,hi] using nil (K := K) i

variable (P : Weyl K n M) (e : τ → Symbol n)

def Dependent := ∃ (q : MvPolynomial τ K) (k : ℕ),
  q ≠ 0 ∧ IsWeightedHomogeneous (weight ∘ e) q k ∧ rename e q ∈ ideal P

theorem repeated (h : ¬Injective e) : Dependent P e := by
  obtain ⟨i,j,he,hij⟩ := not_injective_iff.mp h
  refine ⟨X i-X j,weight (e i),sub_ne_zero.mpr (X_injective.ne hij),?_,?_⟩
  · have hj := isWeightedHomogeneous_X K (weight ∘ e) j
    change IsWeightedHomogeneous _ _ (weight (e j)) at hj
    rw [← he] at hj
    exact (isWeightedHomogeneous_X K (weight ∘ e) i).sub hj
  · rw [map_sub,rename_X,rename_X,he,sub_self]
    exact (ideal P).zero_mem

theorem one_nil (i : τ) (h : LocallyNil (P.action (e i))) : Dependent P e := by
  refine ⟨X i,weight (e i),X_ne_zero _,isWeightedHomogeneous_X K _ _,?_⟩
  rw [rename_X]
  apply (mem_ideal P (Expr.X _)).mpr
  obtain ⟨J,_⟩ := collect P ∅ ∅ ∅
  exact fun v => ⟨J,(h v).mono fun p hp _ => ⟨0,J.L.zero_mem,hp.trans (smul_zero _).symm⟩⟩

theorem criterion (K : Type) [Field K] (B : Pattern n) : Criterion (space K B) := by
  apply (criterion_iff _).mpr
  intro e
  by_cases he : ∀ i, e i ∈ range B.chosen
  · choose f hf using he
    apply repeated
    intro h
    exact (Fintype.not_injective_of_card_lt f (by simp)) fun i j hij => h (by rw [← hf,← hf,hij])
  push Not at he
  obtain ⟨i,hi⟩ := he
  exact one_nil _ _ i (opposite B _ hi)

end Delta

end SharpPeriods.AlgebraicBundleShear
