module

public import PeriodAlgebraicBundleResidue.Coordinates

@[expose] public section

/-! # Projection of polynomial graph modules to étale coframes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleResidue

open AlgebraicBundleShear MvPolynomial

variable {K R I J : Type} [Field K] [CommRing R] [Algebra K R]

def jacobian (z : I → R) (q : I → MvPolynomial I K) : Matrix I I R :=
  fun i j => aeval z (pderiv j (q i))

/-- The polynomial parameters indexed by the image of label are the
retained coordinates. The others vanish. -/
structure Chart (X : Coframe.Coordinates K R J) (I : Type) [Fintype I] where
  z : I → R
  q : I → MvPolynomial I K
  unit : IsUnit (jacobian z q).det
  label : J ↪ I
  value : ∀ i, aeval z (q (label i)) = X.x i
  zero : ∀ i ∉ range label, aeval z (q i) = 0

namespace Chart

variable [Fintype I] {X : Coframe.Coordinates K R J} (A : Chart X I)
  {n : ℕ} (e : I ⊕ I ≃ Fin n)

def graph := Graph.mk e A.q

theorem regular : IsUnit (aeval A.z (Etale.det (A.graph e))) := by
  rw [Etale.det,AlgHom.map_det]
  exact A.unit

def functional := Etale.residue _ _ (A.regular e)

theorem onto : range (aeval A.z : MvPolynomial I K →ₐ[K] R) ⊆ range (A.functional e) := by
  rintro _ ⟨p,rfl⟩
  exact ⟨_,Etale.clear_residue _ _ _ _⟩

theorem horizontal_x (i : J) (p : Poly K n) :
    A.functional e ((A.graph e).module'.x (e (.inl (A.label i))) p) = X.x i * A.functional e p := by
  rw [← A.value i]
  exact Etale.position _ _ _ _ _

theorem horizontal_d (i : J) (p : Poly K n) :
    A.functional e ((A.graph e).module'.d (e (.inl (A.label i))) p) = (X.frame i).op (A.functional e p) := by
  refine Etale.direction _ _ _ _ _ (X.base i) (fun j => ?_) p
  change (X.frame i).op (aeval A.z (A.q j)) = _
  by_cases hj : j ∈ range A.label
  · obtain ⟨k,rfl⟩ := hj
    simp only [A.value,X.dual,A.label.injective.eq_iff]
  · have hi : A.label i ≠ j := fun h => hj ⟨i,h⟩
    rw [A.zero j hj,map_zero,ite_eq_right hi]

theorem normal (i : I) (hi : i ∉ range A.label) (p : Poly K n) :
    A.functional e ((A.graph e).module'.x (e (.inl i)) p) = 0 := by
  have eq := Etale.position _ _ (A.regular e) i p
  change _ = aeval A.z (A.q i) * _ at eq
  rw [A.zero i hi,zero_mul] at eq
  exact eq

theorem tangent (i : I) (p : Poly K n) : A.functional e ((A.graph e).module'.d (e (.inr i)) p) = 0 :=
  Etale.tangent _ _ _ _ _

end Chart

end SharpPeriods.AlgebraicBundleResidue


end

/-! ## A nonsingular polynomial equation for a separable algebraic function -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleResidue

open MvPolynomial AlgebraicBundleShear

namespace Coefficient

variable {K F L T : Type} [Field K] [Field F] [Field L] [Algebra F L] [Algebra K L] (u : T → L)

/-- Every element of the intermediate field is a quotient of polynomials
in the base coordinates. -/
def Dense := ∀ a : F, ∃ b c : MvPolynomial T K, aeval u b ≠ 0 ∧ aeval u c = aeval u b * algebraMap F L a

variable (h : Dense (K := K) (F := F) u) (x : L)

def atX : Option T → L := fun i => i.elim x u

theorem lift_eval (p : MvPolynomial T K) : aeval (atX u x) (rename some p) = aeval u p := by
  rw [aeval_rename]; rfl

theorem none_deriv (p : MvPolynomial T K) : pderiv none (rename some p) = 0 :=
  outside some _ (by simp) p

include h in
theorem clear (p : Polynomial F) : ∃ (b : MvPolynomial T K) (q : MvPolynomial (Option T) K),
    aeval u b ≠ 0 ∧ aeval (atX u x) q = aeval u b * Polynomial.aeval x p ∧
    aeval (atX u x) (pderiv none q) = aeval u b * Polynomial.aeval x (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on with
  | C c =>
    obtain ⟨b,a,hb,ha⟩ := h c
    exact ⟨b,rename some a,hb,by simpa [lift_eval] using ha,by simp [none_deriv]⟩
  | add p q hp hq =>
    obtain ⟨a,f,ha,hf,hf'⟩ := hp
    obtain ⟨b,g,hb,hg,hg'⟩ := hq
    refine ⟨a*b,rename some b * f + rename some a * g,by rw [map_mul]; exact mul_ne_zero ha hb,?_,?_⟩
    · simp only [map_mul,map_add,lift_eval,hf,hg]
      ring
    · simp only [map_add,pderiv_mul,none_deriv,zero_mul,zero_add,map_mul,lift_eval,hf',hg']
      ring
  | monomial k a ih =>
    obtain ⟨b,f,hb,hf,hf'⟩ := ih
    rw [pow_succ,← mul_assoc]
    generalize Polynomial.C a * Polynomial.X ^ k = p at hf hf' ⊢
    refine ⟨b,f*X none,hb,?_,?_⟩
    · simp [hf,atX,mul_assoc]
    · rw [pderiv_mul,Polynomial.derivative_mul]
      simp only [pderiv_X_self,Polynomial.derivative_X,mul_one,map_add,map_mul,aeval_X,
        Polynomial.aeval_X,hf,hf']
      change _ * x + _ = _
      ring

include h in
theorem equation (hx : IsSeparable F x) : ∃ q : MvPolynomial (Option T) K,
    aeval (atX u x) q = 0 ∧ aeval (atX u x) (pderiv none q) ≠ 0 := by
  obtain ⟨b,q,hb,hq,hd⟩ := clear u h x (minpoly F x)
  refine ⟨q,by rw [hq,minpoly.aeval,mul_zero],?_⟩
  rw [hd]
  exact mul_ne_zero hb (Polynomial.Separable.aeval_derivative_ne_zero hx (minpoly.aeval F x))

end Coefficient

end SharpPeriods.AlgebraicBundleResidue


end

/-! ## Block triangular Jacobian matrices -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleResidue

open MvPolynomial AlgebraicBundleShear

namespace Blocks
variable {K R I J : Type} [Field K] [CommRing R] [Algebra K R]
  (a : I → R) (b : J → R) (p : I → MvPolynomial I K) (q : J → MvPolynomial (I⊕J) K)

def join := Sum.elim (fun i => rename Sum.inl (p i)) q

theorem eval_left (i : I) : aeval (Sum.elim a b) (join p q (.inl i)) = aeval a (p i) := by
  rw [join,Sum.elim_inl,aeval_rename]
  rfl

def diagonal : Matrix J J R := fun i j => aeval (Sum.elim a b) (pderiv (.inr j) (q i))

theorem unit [Fintype I] [Fintype J] (ha : IsUnit (jacobian a p).det) (hb : IsUnit (diagonal a b q).det) :
    IsUnit (jacobian (Sum.elim a b) (join p q)).det := by
  let M := jacobian (Sum.elim a b) (join p q)
  have e : M = Matrix.fromBlocks (jacobian a p) 0 M.toBlocks₂₁ (diagonal a b q) := by
    ext (i|i) (j|j)
    · change aeval (Sum.elim a b) (pderiv (.inl j) (rename Sum.inl (p i))) = _
      rw [pderiv_rename Sum.inl_injective,aeval_rename]
      rfl
    · change aeval (Sum.elim a b) (pderiv (.inr j) (rename Sum.inl (p i))) = 0
      rw [outside Sum.inl _ (by simp),map_zero]
    · rfl
    · rfl
  change IsUnit M.det
  rw [e,Matrix.det_fromBlocks_zero₁₂]
  exact ha.mul hb

theorem identity (a : I → R) : jacobian a (X : I → MvPolynomial I K) = 1 := by
  ext i j
  by_cases h : i=j <;> simp [jacobian,h,Matrix.one_apply]

end Blocks

namespace Coefficient
variable {K L T A : Type} [Field K] [Field L] [Algebra K L] (u : T → L) (v : A → L)
  (p : A → MvPolynomial (Option T) K)

def index (i : A) (j : Option T) : T ⊕ A := j.elim (.inr i) .inl
theorem inj (i : A) : Injective (index (T := T) i) := by rintro (_|a) (_|b) <;> simp [index]
def lift (i : A) := rename (index i) (p i)

theorem evaluate (i : A) (a : MvPolynomial (Option T) K) :
    aeval (Sum.elim u v) (rename (index i) a) = aeval (atX u (v i)) a := by
  rw [aeval_rename]
  have e : Sum.elim u v ∘ index i = atX u (v i) := funext fun j => by cases j <;> rfl
  rw [e]

theorem diagonal : Blocks.diagonal u v (lift p) =
    Matrix.diagonal (fun i => aeval (atX u (v i)) (pderiv none (p i))) := by
  ext i j
  rcases eq_or_ne j i with rfl|h
  · rw [Matrix.diagonal_apply_eq]
    change aeval _ (pderiv (index j none) (rename (index j) _)) = _
    rw [pderiv_rename (inj _),evaluate]
  · rw [Matrix.diagonal_apply_ne _ h.symm]
    change aeval _ (pderiv (.inr j) (rename (index i) _)) = _
    have hi : (.inr j : T ⊕ A) ∉ range (index i) := by
      rintro ⟨_|l,he⟩
      · exact h (Sum.inr_injective he.symm)
      · exact Sum.inl_ne_inr he
    rw [outside _ _ hi,map_zero]

def system := Blocks.join (X : T → MvPolynomial T K) (lift p)
theorem unit [Fintype T] [Fintype A]
    (hd : ∀ i, aeval (atX u (v i)) (pderiv none (p i)) ≠ 0) :
    IsUnit (jacobian (Sum.elim u v) (system p)).det := by
  apply Blocks.unit
  · rw [Blocks.identity,Matrix.det_one]; exact isUnit_one
  rw [diagonal,Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)

end Coefficient

end SharpPeriods.AlgebraicBundleResidue
