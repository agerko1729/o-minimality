module

public import PeriodAlgebraicBundleLine.LineBasis
public import PeriodAlgebraicBundleLine.Projection

@[expose] public section

/-! # Generic bases and polynomial control of relations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

open AlgebraicBundleGrowth
namespace Line
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] (P : Weyl K 1 M)

def ev := Polynomial.aeval (R := K) (P.x 0)
def sum {r : ℕ} (v : Fin r → M) (a : Fin r → Polynomial K) : M := ∑ i, ev P (a i) (v i)
theorem mul_sum {r : ℕ} (v : Fin r → M) (a : Fin r → Polynomial K) (g : Polynomial K) :
    ev P g (sum P v a) = sum P v (fun i => g*a i) := by
  simp only [sum,map_sum,map_mul,Module.End.mul_apply]

structure Frame where
  rank : ℕ
  v : Fin rank → M
  p : Polynomial K
  nz : p ≠ 0
  independent : ∀ a, sum P v a = 0 → ∀ i, a i = 0
  full : ∀ x, ∃ k a, ev P (p^k) x = sum P v a

theorem exists_frame [CharZero K] (h : P.Holonomic) : Nonempty (Frame P) := by
  let _ : Module (Polynomial K) M := Module.compHom M (ev P).toRingHom
  let _ : IsScalarTower K (Polynomial K) M := IsScalarTower.of_algebraMap_smul (fun a x => by
    change Polynomial.aeval (P.x 0) (Polynomial.C a) x = a • x
    rw [Polynomial.aeval_C]; rfl)
  let t := fun _ : Fin 1 => (Polynomial.X : Polynomial K)
  have he (i) : P.x i = Polynomials.mult K (t i) := by
    rw [Subsingleton.elim i 0]
    refine LinearMap.ext fun w => ?_
    change P.x 0 w = Polynomial.aeval (P.x 0) Polynomial.X w
    rw [Polynomial.aeval_X]
  have ht : Bijective (MvPolynomial.aeval (R := K) t) := by
    have e : MvPolynomial.aeval t = (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [MvPolynomial.aeval_X]
      change t i = MvPolynomial.uniqueAlgEquiv K (Fin 1) (MvPolynomial.X i)
      rw [MvPolynomial.uniqueAlgEquiv_apply,MvPolynomial.eval₂_X]
    rw [e]
    exact (MvPolynomial.uniqueAlgEquiv K (Fin 1)).bijective
  obtain ⟨p,hp,r,v,hv,hs⟩ := Basis.free P t he ht h
  refine ⟨r,v,p,hp,Fintype.linearIndependent_iff.mp hv,fun x => ?_⟩
  obtain ⟨k,hk⟩ := hs x
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hk
  exact ⟨k,a,ha.symm⟩

theorem derivative (p : Polynomial K) (x : M) :
    P.d 0 (ev P p x) = ev P p.derivative x + ev P p (P.d 0 x) := by
  have hh (w : M) : P.d 0 (P.x 0 w) = w + P.x 0 (P.d 0 w) := by
    simpa only [sub_eq_iff_eq_add,↓reduceIte] using P.dx_apply 0 0 w
  unfold ev
  induction p using Polynomial.induction_on generalizing x with
  | C a =>
    simp only [Polynomial.aeval_C,Polynomial.derivative_C,map_zero,LinearMap.zero_apply,zero_add]
    exact map_smul _ _ _
  | add p q h k => simp only [map_add,LinearMap.add_apply,h,k]; abel
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,Polynomial.derivative_mul,Polynomial.derivative_X,mul_one]
    generalize Polynomial.C a * Polynomial.X ^ n = t at *
    simp only [map_mul,map_add,Polynomial.aeval_X,Module.End.mul_apply,LinearMap.add_apply,ih,hh]
    abel

namespace Frame
variable {P} (B : Frame P)
theorem unique {a b} (h : sum P B.v a = sum P B.v b) : a = b := by
  have e : sum P B.v (a-b) = 0 := by
    simp only [sum,Pi.sub_apply,map_sub,LinearMap.sub_apply,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp (funext (B.independent (a-b) e))

theorem kills (p : Polynomial K) (hp : p ≠ 0) (v : M) (h : ev P p v = 0) :
    ∃ k, ev P (B.p^k) v = 0 := by
  obtain ⟨k,b,hb⟩ := B.full v
  have e : sum P B.v (fun i => p * b i) = 0 := by
    rw [← mul_sum,← hb,← Module.End.mul_apply,← map_mul,mul_comm,map_mul,Module.End.mul_apply,h,map_zero]
  have zero (i) : b i = 0 := (mul_eq_zero.mp (B.independent _ e i)).resolve_left hp
  exact ⟨k,hb.trans (by simp [sum,zero])⟩

end Frame
end Line

namespace Sheet
variable {K R I : Type} [Field K] [CharZero K] [CommRing R] [Algebra K R] [Fintype I]
    (X : Sheet K R (Option I))

abbrev complex := Forms.vertical X.frame
abbrev Frame := Line.Frame X.complex.op

theorem framed : Nonempty X.Frame := Line.exists_frame _ X.projection.holonomic
end Sheet

end SharpPeriods.AlgebraicBundleLine


end

/-! ## Specialization of a holonomic connection at good scalars -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

open AlgebraicBundleGrowth
namespace Line
variable {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : Weyl K 1 M) (a : K)
abbrev param := Polynomial.X - Polynomial.C a
theorem param_eq (v : M) : ev P (param a) v = P.x 0 v - a • v := by
  rw [param,ev,map_sub,Polynomial.aeval_X,Polynomial.aeval_C]; rfl

theorem eigen (x : M) (h : ev P (param a) x = 0) (p : Polynomial K) : ev P p x = p.eval a • x := by
  obtain ⟨g,hg⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := a) (p := p)
  have t : ev P (p - Polynomial.C (p.eval a)) x = 0 := by
    rw [hg,mul_comm,map_mul,Module.End.mul_apply,h,map_zero]
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero,ev,Polynomial.aeval_C] at t
  exact t

theorem specialize (f : M →ₗ[K] N) (h : ∀ x, f (ev P (param a) x) = 0)
    (p : Polynomial K) (x : M) : f (ev P p x) = p.eval a • f x := by
  obtain ⟨g,hg⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := a) (p := p)
  have t : f (ev P (p - Polynomial.C (p.eval a)) x) = 0 := by
    rw [hg,map_mul,Module.End.mul_apply,h]
  rw [map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero,ev,Polynomial.aeval_C] at t
  exact t.trans (map_smul f _ _)

namespace Frame
variable {P} (B : Frame P) {a} (ha : B.p.eval a ≠ 0)
include ha in
theorem injective : Injective (ev P (param a)) := by
  refine LinearMap.ker_eq_bot.mp (bot_unique ?_)
  intro x h
  obtain ⟨k,hk⟩ := B.kills (param a) (Polynomial.X_sub_C_ne_zero _) x h
  rw [eigen P a x h,Polynomial.eval_pow] at hk
  exact (smul_eq_zero.mp hk).resolve_left (pow_ne_zero _ ha)

variable (f : M →ₗ[K] N) (e : (ev P (param a)).range = f.ker)
include ha e in
theorem independent_at : LinearIndependent K (fun i => f (B.v i)) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  let u := fun i => Polynomial.C (c i)
  have ez (i) : ev P (u i) (B.v i) = c i • B.v i := by unfold u ev; rw [Polynomial.aeval_C]; rfl
  have h : sum P B.v u ∈ f.ker := by
    change f (sum _ _ _) = 0
    simpa only [sum,ez,map_sum,map_smul] using hc
  obtain ⟨x,hx⟩ := e.ge h
  obtain ⟨k,g,hg⟩ := B.full x
  have hh : sum P B.v (fun i => B.p^k*u i) = sum P B.v (fun i => param a*g i) := by
    rw [← mul_sum,← mul_sum,← hx,← hg,← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,mul_comm]
  have w := congrArg (Polynomial.eval a) (congrFun (B.unique hh) i)
  simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_pow,
    u,param,sub_self,zero_mul] at w
  exact (mul_eq_zero.mp w).resolve_left (pow_ne_zero _ ha)

include ha e in
theorem span_at (hf : Surjective f) : ⊤ ≤ Submodule.span K (range (fun i => f (B.v i))) := by
  intro y _
  obtain ⟨x,rfl⟩ := hf y
  obtain ⟨k,g,hg⟩ := B.full x
  have hh := congrArg f hg
  have h : ∀ v, f (ev P (param a) v) = 0 := fun v => e.le ⟨v,rfl⟩
  simp only [sum,map_sum,specialize P a f h,Polynomial.eval_pow] at hh
  refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun i => (B.p.eval a ^ k)⁻¹ * (g i).eval a,?_⟩
  simp only [mul_smul,← Finset.smul_sum,← hh,inv_smul_smul₀ (pow_ne_zero _ ha)]

def basis (hf : Surjective f) := Module.Basis.mk (B.independent_at ha f e) (B.span_at ha f e hf)

end Frame
end Line

end SharpPeriods.AlgebraicBundleLine
