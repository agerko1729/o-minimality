module

public import PeriodRelativeBettiMonodromy.Order

@[expose] public section

/-!
# Nilpotence bounds under duality, inverse transport, restriction, and quotient
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Monodromy

open scoped BigOperators

open Module Function

section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def Killed (f : V ≃ₗ[K] V) (k n : ℕ) : Prop := (f.toLinearMap ^ k - 1)^n = 0

theorem inverse (f : V ≃ₗ[K] V) {k n : ℕ} (h : Killed f k n) : Killed f.symm k n := by
  let A := f.toLinearMap
  let B := f.symm.toLinearMap
  have h₁ : A*B = 1 := LinearMap.ext f.apply_symm_apply
  have h₂ : B*A = 1 := LinearMap.ext f.symm_apply_apply
  have hab : Commute B A := h₂.trans h₁.symm
  have h₃ : B^k*A^k=1 := by rw [← hab.mul_pow,h₂,one_pow]
  have e : B^k-1 = (-B^k)*(A^k-1) := by rw [neg_mul,mul_sub,mul_one,h₃,neg_sub]
  have c := (hab.pow_pow k k).neg_left.sub_right (Commute.one_right _)
  change (B^k-1)^n = 0
  rw [e,c.mul_pow,h,mul_zero]

theorem dual (f : V ≃ₗ[K] V) {k n : ℕ} (h : Killed f k n) : Killed f.dualMap k n := by
  let A := f.toLinearMap
  let B := f.dualMap.toLinearMap
  have hp (m : ℕ) (a : Dual K V) (v : V) : (B^m) a v = a ((A^m) v) := by
    induction m generalizing v with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ' B, pow_succ A]
      exact ih (f v)
  let U := A^k - 1
  let W := B^k - 1
  have he (a : Dual K V) (v : V) : W a v = a (U v) := by
    change (B^k) a v - a v = a ((A^k) v - v)
    rw [map_sub,hp]
  have hu (m : ℕ) (a : Dual K V) (v : V) : (W^m) a v = a ((U^m) v) := by
    induction m generalizing v with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ' W,pow_succ U]
      exact (he _ _).trans (ih (U v))
  refine LinearMap.ext fun a => LinearMap.ext fun v => ?_
  change (W^n) a v = 0
  rw [hu,show U^n = 0 from h,LinearMap.zero_apply,map_zero]

end

variable {K L V W : Type*} [Field K] [Field L] [AddCommGroup V] [AddCommGroup W] [Module K V] [Module L W]
  (f : V ≃ₗ[K] V) (g : W ≃ₗ[L] W) (i : V →+ W) (h : ∀ v, i (f v) = g (i v))

theorem intertwine (a : End K V) (b : End L W) (k : ℕ) (he : ∀ v, i (a v) = b (i v)) (v : V) :
    i ((a^k) v) = (b^k) (i v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,he,ih]

include h

theorem powers (k n : ℕ) (v : V) :
    i (((f.toLinearMap^k-1)^n) v) = ((g.toLinearMap^k-1)^n) (i v) := by
  apply intertwine
  intro w
  change i ((f.toLinearMap^k) w - w) = (g.toLinearMap^k) (i w) - i w
  rw [map_sub,intertwine i _ _ k h]

theorem sub {k n : ℕ} (hi : Injective i) (hg : Killed g k n) : Killed f k n := by
  apply LinearMap.ext
  intro v
  apply hi
  rw [powers f g i h,hg,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

theorem quotient {k n : ℕ} (hi : Surjective i) (hf : Killed f k n) : Killed g k n := by
  apply LinearMap.ext
  rintro w
  obtain ⟨v,rfl⟩ := hi w
  rw [← powers f g i h,hf,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

end SharpPeriods.RelativeBetti.Monodromy
