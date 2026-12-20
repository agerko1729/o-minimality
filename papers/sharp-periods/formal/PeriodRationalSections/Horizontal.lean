module

public import PeriodAlgebraicBundleFree.Generators
public import PeriodRationalSections.Generic

@[expose] public section

/-!
# Separation of regular functions by complex points
-/

namespace SharpPeriods.RationalSections

open Set Function Filter RationalEtale RationalFunctions

set_option autoImplicit false

noncomputable section

/-!
## Differentiating along affine coordinate germs
-/

section rDiff

open scoped Classical Topology
variable {n : ℕ} {R : Type} [CommRing R] [Algebra ℂ R] {t : Fin n → R}
    {d : Fin n → Derivation ℂ R R} (h : Variation.Coordinates t d)
include h

theorem read_deriv (i : Fin n) (p : Poly n) : d i (read t p) = read t (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [RationalEtale.read]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,Derivation.leibniz,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,hp]
    rw [show read t (MvPolynomial.X j) = _ from MvPolynomial.aeval_X ..,h.dual,MvPolynomial.pderiv_X]
    by_cases e : i = j <;> simp [e,eq_comm] <;> ring

omit h
namespace Local
variable {x : Pt R} (u : Local t x) (i : Fin n)

def slope (f : Pt R → ℂ) := fderiv ℂ (f ∘ u.g) (coords t x) (Pi.single i 1)

theorem mul {f g : Pt R → ℂ} (hf : DifferentiableAt ℂ (f ∘ u.g) (coords t x))
    (hg : DifferentiableAt ℂ (g ∘ u.g) (coords t x)) :
    u.slope i (fun x => f x * g x) = f x * u.slope i g + g x * u.slope i f := by
  change fderiv ℂ (fun y => (f ∘ u.g) y * (g ∘ u.g) y) _ _ = _
  rw [fderiv_fun_mul hf hg,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    comp_apply,comp_apply,u.center]
  rfl

theorem axes (j : Fin n) : u.slope i (fun y => y (t j)) = if j = i then 1 else 0 := by
  have he : (fun y => u.g y (t j)) =ᶠ[𝓝 (coords t x)] (fun y => y j) :=
    u.right.mono fun y hy => congrFun hy j
  change fderiv ℂ (fun y => u.g y (t j)) _ _ = _
  rw [he.fderiv_eq,(hasFDerivAt_apply (𝕜 := ℂ) j _).fderiv,ContinuousLinearMap.proj_apply,Pi.single_apply]

include h in
theorem regular (a : R) : u.slope i (fun z => z a) = x (d i a) := by
  let v := fun a => u.slope i (fun z => z a)
  have hb (c : ℂ) : v (algebraMap ℂ R c) = 0 := by simp [v,slope,comp_def]
  have ha (a b : R) : v (a+b) = v a + v b := by
    simp only [v,slope,comp_def,map_add,
      fderiv_fun_add (u.analytic a).differentiableAt (u.analytic b).differentiableAt,add_apply]
  have hm (a b : R) : v (a*b) = x a * v b + x b * v a := by
    simp only [v,map_mul]
    exact u.mul i (f := fun z => z a) (g := fun z => z b)
      (u.analytic a).differentiableAt (u.analytic b).differentiableAt
  have he := h.tangent x v hb ha hm i (fun j hj => by simp [v,u.axes,hj]) a
  simpa [v,u.axes] using he
end Local

end rDiff

/-!
## Regularity of horizontal sections by differential simplicity
-/

section rSolve

open scoped Classical
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {ι : Type} [Fintype ι]
  (t : Fin n → R) (B : Fin n → ι → ι → R) (f : ι → Pt R → ℂ)

def Horizontal := ∀ x, ∃ u : Local t x, ∀ j, AnalyticAt ℂ (f j ∘ u.g) (coords t x) ∧
  ∀ i, u.slope i (f j) = ∑ k, x (B i j k) * f k x

variable {t B f} {d : Fin n → Derivation ℂ R R} (hc : Variation.Coordinates t d)
    (h : Horizontal t B f)

include h in
theorem Horizontal.analytic (j : ι) : Holomorphic t (f j) :=
  fun x => ⟨(h x).choose,((h x).choose_spec j).1⟩

include hc h in
theorem stable (i : Fin n) (q : Poly n) (hq : q ∈ ⨅ j, ideal t (f j)) :
    MvPolynomial.pderiv i q ∈ ⨅ j, ideal t (f j) := by
  rw [Submodule.mem_iInf] at hq ⊢
  choose a ha using hq
  intro j
  refine ⟨d i (a j) - ∑ k, B i j k * a k,fun x => ?_⟩
  obtain ⟨u,hu⟩ := h x
  have e : (fun y : Pt R => y (read t q) * f j y) = fun y => y (a j) := funext (ha j)
  have hh := congrArg (u.slope i) e
  rw [u.mul i (f := fun y => y (read t q)) (g := f j)
    (u.analytic _).differentiableAt (hu j).1.differentiableAt, (hu j).2 i,Local.regular hc,Local.regular hc,
    read_deriv hc,Finset.mul_sum] at hh
  rw [map_sub,map_sum,← hh]
  have he : (∑ k, x (read t q) * (x (B i j k) * f k x)) = ∑ k, x (B i j k * a k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_left_comm,ha,map_mul]
  rw [he]
  ring

include hc h in
theorem remove (hg : ∀ j, Generic t (f j)) (j : ι) : Regular (f j) := by
  have he := simple _ (common hg) (stable hc h)
  apply (regular_iff (t := t)).mpr
  apply iInf_le (fun k => ideal t (f k)) j
  rw [he]
  trivial

include hc h in
theorem regular [Algebra.Smooth ℂ R] {E : AffineRings.Affine R} (hd : ∀ j, Defined E (f j)) (j : ι) :
    Regular (f j) :=
  remove hc h (fun k => generic (SpecializationModules.etale hc) (hd k) (h.analytic k)) j

end rSolve

/-!
## Separation of regular functions by complex points
-/

section rReduced

open scoped Classical TensorProduct
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}

theorem reduced (h : (read t).toRingHom.Etale) : IsReduced R := by
  let A := Poly n
  let _ : Algebra A R := (read t).toRingHom.toAlgebra
  have : Algebra.Etale A R := RingHom.etale_algebraMap.mp h
  let K := FractionRing A
  let S := K ⊗[A] R
  have := Algebra.FormallyUnramified.isReduced_of_field K S
  let f : R →ₐ[A] S := Algebra.TensorProduct.includeRight
  have hi : Injective f := by
    intro a b he
    obtain ⟨c,hc⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors A) ((TensorProduct.mk A K R) 1)).mp he
    exact smul_right_injective R (nonZeroDivisors.ne_zero c.property) hc
  exact ⟨fun x hx => hi (by rw [map_zero]; exact (hx.map f).eq_zero)⟩

theorem ext [IsReduced R] [Algebra.FiniteType ℂ R] {a b : R} (h : ∀ x : Pt R, x a = x b) : a = b := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ℂ)
  apply sub_eq_zero.mp
  change a-b ∈ (⊥ : Ideal R)
  rw [← Ideal.radical_bot_of_isReduced,Ideal.radical_eq_jacobson]
  apply Ideal.mem_sInf.mpr
  rintro I ⟨_,hI⟩
  have : I.IsMaximal := hI
  obtain ⟨x,hx⟩ := AlgebraicBundleFree.complex_quotient I
  rw [← hx]
  change x (a-b) = 0
  rw [map_sub,h,sub_self]

theorem coordinate_ext [Algebra.Smooth ℂ R] {d : Fin n → Derivation ℂ R R} (hc : Variation.Coordinates t d)
    {a b : R} (h : ∀ x : Pt R, x a = x b) : a = b := by
  have := reduced (SpecializationModules.etale hc)
  exact ext h

end rReduced

end
end SharpPeriods.RationalSections
