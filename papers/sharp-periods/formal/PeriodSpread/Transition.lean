module

public import PeriodSpread.Lifts

@[expose] public section

/-!
# Commuting derivatives on a finite separable extension
-/

namespace SharpPeriods.Spread

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Transition matrices of regular logarithmic pullbacks
-/

section Transition

open SharpPeriods.Lattice Cartan
open scoped Classical

namespace Smooth

variable {K R S H : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  (P : Smooth K R) (Q : Smooth K S) (D : Calculus K H) (f : R →ₐ[K] S)

/-- A logarithmic one-form has a regular pullback when its
numerator is divisible by the pullback of its parameter. -/
structure Compatible : Prop where
  regular : ∀ i, IsLeftRegular (f (P.weight i))
  divides : ∀ j i, f (P.weight i) ∣ (Q.frame D j).op (f (P.x i))

theorem compatible (h : P.logarithmic = ∅) : P.Compatible Q D f := by
  have he (i) : P.weight i = 1 := by simp [weight,h]
  refine ⟨fun i => ?_,fun j i => ?_⟩
  · rw [he,map_one]; exact isUnit_one.isRegular.left
  · rw [he,map_one]; exact one_dvd _

namespace Compatible

variable {P Q D f} (g : P.Compatible Q D f)

def transition : Map (H⊕P.Index) (H⊕Q.Index) R S where
  ring := f.toRingHom
  matrix j := Sum.elim (fun i => if j = .inl i then 1 else 0) (fun i => (g.divides j i).choose)

theorem adapted : g.transition.Adapted := ⟨fun _ _ => rfl,fun b c => by simp [transition]⟩

theorem parameter (j : H⊕Q.Index) (i : P.Index) :
    (Q.frame D j).op (f (P.x i)) = f (P.weight i) * g.transition.matrix j (.inr i) := (g.divides j i).choose_spec

theorem weight_rule (j : H⊕Q.Index) (i : P.Index) :
    (Q.frame D j).op (f (P.weight i)) =
      (if i ∈ P.logarithmic then f (P.x i) else 0) * g.transition.matrix j (.inr i) := by
  by_cases e : i ∈ P.logarithmic
  · simp only [weight,ite_eq_left e,g.parameter]
  · simp only [weight,ite_eq_right e,map_one,(Q.frame D j).one,zero_mul]

theorem curl (h : Commuting D) (j k : H⊕Q.Index) (i : H⊕P.Index) :
    (Q.frame D j).op (g.transition.matrix k i) = (Q.frame D k).op (g.transition.matrix j i) := by
  cases i with
  | inl b =>
    have ho (u v : H⊕Q.Index) : (Q.frame D u).op (g.transition.matrix v (.inl b)) = 0 := by
      change (Q.frame D u).op (if v = .inl b then 1 else 0) = _
      split
      · exact (Q.frame D u).one
      · exact map_zero _
    rw [ho,ho]
  | inr i =>
    have hh := Q.commutes h j k (f (P.x i))
    rw [g.parameter,g.parameter,(Q.frame D j).product,(Q.frame D k).product,g.weight_rule,g.weight_rule] at hh
    apply g.regular i
    linear_combination hh

end Compatible
end Smooth

end Transition

/-!
## Chain rule for implicit coordinates on comparable charts
-/

section Chain

open SharpPeriods.Lattice Cartan
open scoped Classical

namespace Smooth.Compatible

variable {K R S H : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  [Fintype H] {P : Smooth K R} {Q : Smooth K S} {D : Calculus K H} {f : R →ₐ[K] S}
  (g : P.Compatible Q D f)

theorem chain_const (j : H⊕Q.Index) (a : K) :
    (Q.frame D j).op (f (algebraMap K R a)) =
      ∑ i, g.transition.matrix j i * f ((P.frame D i).op (algebraMap K R a)) := by
  rw [Fintype.sum_sum_type]
  simp only [P.frame_const,map_zero,mul_zero,Finset.sum_const_zero,add_zero,P.frame_lift,f.commutes]
  cases j with
  | inl j => simp [g.adapted.one,Q.frame_lift]
  | inr j => simp [g.adapted.zero,Q.frame_const]

theorem chain_param (j : H⊕Q.Index) (b : P.Index) :
    (Q.frame D j).op (f (P.x b)) = ∑ i, g.transition.matrix j i * f ((P.frame D i).op (P.x b)) := by
  rw [g.parameter,Finset.sum_eq_single (.inr b)]
  · rw [P.frame_x,ite_eq_left rfl,mul_comm]
  · intro i _ hi; rw [P.frame_x,ite_eq_right hi,map_zero,mul_zero]
  · simp

theorem chain (j : H⊕Q.Index) (a : R) :
    (Q.frame D j).op (f a) = ∑ i, g.transition.matrix j i * f ((P.frame D i).op a) :=
  P.unique (Cross.fromTarget f.toRingHom (Q.frame D j)) (Cross.fromSource f.toRingHom _ (P.frame D))
    (g.chain_const j) (g.chain_param j) a

theorem closed (h : Commuting D) : g.transition.Closed (P.frame D) (Q.frame D) := ⟨g.chain,g.curl h⟩

variable {T : Type} [CommRing T] [Algebra K T] {A : Smooth K T} {k : S →ₐ[K] T}
  (l : Q.Compatible A D k) (u : P.Compatible A D (k.comp f))

theorem compare (v : H⊕A.Index) (i : P.Index) :
    (l.transition.compose g.transition).matrix v (.inr i) = u.transition.matrix v (.inr i) := by
  apply u.regular i
  change k (f (P.weight i)) * (∑ j, l.transition.matrix v j * k (g.transition.matrix j (.inr i))) =
    (k.comp f) (P.weight i) * u.transition.matrix v (.inr i)
  rw [← u.parameter,AlgHom.comp_apply,l.chain,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [g.parameter,map_mul]
  ring

theorem composition : l.transition.compose g.transition = u.transition := by
  have he : (l.transition.compose g.transition).matrix = u.transition.matrix := by
    funext v i
    cases i with
    | inr i => exact g.compare l u v i
    | inl i =>
      change (∑ j, l.transition.matrix v j * k (if j = .inl i then 1 else 0)) = if v = .inl i then 1 else 0
      rw [Finset.sum_eq_single (.inl i)]
      · rw [ite_eq_left rfl,map_one,mul_one]; rfl
      · intro j _ hj; rw [ite_eq_right hj,map_zero,mul_zero]
      · simp
  exact congrArg (Cartan.Map.mk (k.comp f).toRingHom) he

end Smooth.Compatible

end Chain

/-!
## Algebraic pullbacks of normal crossing divisors
-/

section Monomial

open SharpPeriods.Lattice
open scoped Classical

namespace Smooth

variable {K R S H : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  (P : Smooth K R) (Q : Smooth K S) (D : Calculus K H) (f : R →ₐ[K] S)

/-- Products of local boundary parameters with units. -/
def monomials := Submonoid.closure ({a : R | IsUnit a} ∪ range P.weight)

def tangent : Submonoid R where
  carrier := {x | ∀ j, x ∣ (P.frame D j).op x}
  one_mem' _ := one_dvd _
  mul_mem' hx hy j := by
    rw [(P.frame D j).product]
    exact dvd_add (mul_dvd_mul_right (hx j) _) (mul_dvd_mul_left _ (hy j))

theorem weight_mem (i : P.Index) : P.weight i ∈ P.tangent D := by
  intro j
  by_cases e : i ∈ P.logarithmic
  · rw [weight,ite_eq_left e,P.frame_x,weight,ite_eq_left e]
    split
    · exact dvd_rfl
    · exact dvd_zero _
  · rw [weight,ite_eq_right e]; exact one_dvd _

theorem monomials_le : P.monomials ≤ P.tangent D := by
  apply Submonoid.closure_le.mpr
  rintro x (hx | ⟨i,rfl⟩)
  · exact fun _ => (show IsUnit x from hx).dvd
  · exact P.weight_mem D i

/-- Algebraic boundary compatibility is independent of the
choice of base derivations. -/
def Preserves := ∀ i ∈ P.logarithmic, IsLeftRegular (f (P.x i)) ∧ f (P.x i) ∈ Q.monomials

theorem Preserves.compatible (h : P.Preserves Q f) : P.Compatible Q D f := by
  refine ⟨fun i => ?_,fun j i => ?_⟩
  · by_cases e : i ∈ P.logarithmic
    · rw [weight,ite_eq_left e]; exact (h i e).1
    · rw [weight,ite_eq_right e,map_one]; exact isUnit_one.isRegular.left
  · by_cases e : i ∈ P.logarithmic
    · rw [weight,ite_eq_left e]; exact Q.monomials_le D (h i e).2 j
    · rw [weight,ite_eq_right e,map_one]; exact one_dvd _

end Smooth

end Monomial

/-!
## Commuting derivatives on a finite separable extension
-/

section Calculus

open SharpPeriods.Lattice Descent Horizontal.Principal Boxes

variable {K L : Type} [Field K] [Field L] [Algebra K L] (D : RingDerivative L)
  (h : ∀ a, D.op (algebraMap K L a) = 0)

include h in
theorem polynomial_rule (x : L) (p : Polynomial K) :
    D.op (Polynomial.aeval x p) = Polynomial.aeval x p.derivative * D.op x := by
  induction p using Polynomial.induction_on with
  | C c => simp [h]
  | add a b ha hb => simp only [map_add,ha,hb,add_mul]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,Polynomial.derivative_mul,Polynomial.derivative_X,mul_one]
    rw [map_mul,D.product,ih]
    simp only [map_add,map_mul,Polynomial.aeval_X]
    ring

include h in
theorem separable {x : L} (hx : IsSeparable K x) : D.op x = 0 := by
  have he := polynomial_rule D h x (minpoly K x)
  rw [minpoly.aeval,map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Polynomial.Separable.aeval_derivative_ne_zero hx (minpoly.aeval K x))

variable {n d : ℕ} [Algebra (FunctionField n) K] {F : Calculus K (Fin n)}
  (E : Descent.Basis (FunctionField n) K d) (hf : Extends F ordinary)

include E hf in
theorem commute_base : Commuting F := by
  let : Module.Finite (FunctionField n) K := E.symm.finiteDimensional
  intro i j x
  let U := Gauss.bracket (RingDerivative.mk (F.diff i) (F.product i)) ⟨F.diff j,F.product j⟩
  let g := algebraMap (FunctionField n) K
  have hu (u : FunctionField n)
      (h : ∀ a b, ordinary.diff a (ordinary.diff b u) = 0) : U.op (g u) = 0 := by
    change F.diff i (F.diff j (g u)) - F.diff j (F.diff i (g u)) = 0
    rw [hf,hf,hf,hf,h,h,sub_self]
  have hm (u : CPoly n) : g (polyMap n u) ∈ U.fixed := by
    induction u using MvPolynomial.induction_on with
    | C a => exact hu (coefficients a) (fun _ _ => by simp)
    | add a b ha hb => rw [map_add,map_add]; exact U.fixed.add_mem ha hb
    | mul_X p k hp =>
      rw [map_mul,map_mul]
      exact U.fixed.mul_mem hp (hu (Nil.pos k) (fun a b => by
        by_cases e : b=k <;> simp [e,Calculus.one]))
  have hd (u : FunctionField n) : U.op (g u) = 0 := by
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (CPoly n) u
    rw [map_div₀,div_eq_mul_inv]
    apply U.fixed.mul_mem (hm a)
    change (g (polyMap n b))⁻¹ ∈ U.fixed
    by_cases e : g (polyMap n b) = 0
    · rw [e,inv_zero]; exact U.fixed.zero_mem
    · exact U.fixed_inv (hm b) (mul_inv_cancel₀ e)
  exact sub_eq_zero.mp (separable U hd (Algebra.IsSeparable.isSeparable (FunctionField n) x))

end Calculus

end
end SharpPeriods.Spread
