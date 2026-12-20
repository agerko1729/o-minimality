module

public import PeriodSpecializationEtale.Theorem
public import PeriodSpecializationSmooth.Theorem
public import PeriodVariation.Coordinates

@[expose] public section

/-!
# The exact coordinates of an algebraic connection supply its one-forms
-/

namespace SharpPeriods.SpecializationModules

open FormalConnection SharpPeriods.Lattice SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## Systems of algebraic one-forms and their pullbacks
-/

section System

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C]
  {n r : ℕ}

/-- A matrix of algebraic one-forms written as a finite sum of
matrices of functions times exact differentials. -/
structure Forms (A : Type) (n r : ℕ) where
  u : Fin n → A
  Y : Fin n → Matrix (Fin r) (Fin r) A

namespace Forms

variable (S : Forms A n r)

def pull (f : A →ₐ[ℂ] B) : Forms B n r :=
  ⟨fun i => f (S.u i),fun i j l => f (S.Y i j l)⟩

theorem pull_comp (f : A →ₐ[ℂ] B) (g : B →ₐ[ℂ] C) : (S.pull f).pull g = S.pull (g.comp f) := rfl

def matrix (d : Derivation ℂ A A) : Matrix (Fin r) (Fin r) A :=
  fun j l => ∑ i, d (S.u i) * S.Y i j l

def apply (d : Derivation ℂ A A) : Row A r →+ Row A r where
  toFun x j := d (x j) + ∑ i, x i * S.matrix d i j
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]; abel

theorem product (d : Derivation ℂ A A) (a : A) (x : Row A r) :
    S.apply d (a • x) = d a • x + a • S.apply d x := by
  ext j
  change d (a*x j) + ∑ i, (a*x i) * S.matrix d i j =
    d a * x j + a * (d (x j) + ∑ i, x i * S.matrix d i j)
  rw [d.leibniz,smul_eq_mul,smul_eq_mul,mul_comm (x j),mul_add,Finset.mul_sum]
  simp only [mul_assoc]
  abel

theorem pull_apply (f : A →ₐ[ℂ] B) (d : Derivation ℂ A A) (v : Derivation ℂ B B)
    (hv : ∀ x, f (d x) = v (f x)) (x : Row A r) :
    f ∘ S.apply d x = (S.pull f).apply v (f ∘ x) := by
  ext j
  change f (d (x j) + ∑ i, x i * S.matrix d i j) =
    v (f (x j)) + ∑ i, f (x i) * (S.pull f).matrix v i j
  simp only [matrix,pull,map_add,map_sum,map_mul,hv]

end Forms

end System

/-!
## Free realizations of an algebraic differential module
-/

section Module

/-- The vector-field description of a left differential module on a
smooth affine variety. -/
structure Differential (A : Type) [CommRing A] [Algebra ℂ A] where
  sections : Type
  [group : AddCommGroup sections]
  [mod : Module A sections]
  connection : Flat A sections

attribute [instance] Differential.group Differential.mod

variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
  (P : Differential A) (S : Forms A n r)

/-- A free frame with the specified matrix of algebraic one-forms. -/
structure Model where
  basis : Module.Basis (Fin r) A P.sections
  equation : ∀ d j, P.connection.apply d (basis j) = ∑ l, S.matrix d j l • basis l

namespace Model
variable {P S} (M : Model P S)

def encode : Row A r ≃ₗ[A] P.sections := M.basis.equivFun.symm

theorem encode_apply (x : Row A r) : M.encode x = ∑ j, x j • M.basis j :=
  M.basis.equivFun_symm_apply x

theorem horizontal (d : Derivation ℂ A A) (x : Row A r) :
    P.connection.apply d (M.encode x) = M.encode (S.apply d x) := by
  rw [encode_apply,encode_apply]
  change _ = ∑ j, (d (x j) + ∑ i, x i * S.matrix d i j) • M.basis j
  simp only [map_sum,P.connection.leibniz,Finset.sum_add_distrib,add_smul,M.equation,
    Finset.smul_sum,Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm]

end Model

end Module

/-!
## The exact coordinates of an algebraic connection supply its one-forms
-/

section Coordinates

variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ} {t : Fin n → A}
  {d : Fin n → Derivation ℂ A A} (h : Variation.Coordinates t d)

include h in
theorem dual (i j : Fin n) : d i (t j) = if i=j then 1 else 0 := by
  rw [h.dual]
  by_cases he : i=j <;> simp [he]

include h in
theorem etale [Algebra.Smooth ℂ A] :
    (MvPolynomial.aeval t : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A).toRingHom.Etale :=
  SpecializationEtale.etale t d (dual h) h.span

include h in
theorem expand (e : Derivation ℂ A A) : e = ∑ i, e (t i) • d i := by
  apply h.separates
  intro j
  simp [Derivation.smul_apply,h.dual]

def model (P : Differential A) (e : Module.Basis (Fin r) A P.sections) :
    Model P ⟨t,Variation.matrix P.connection d e⟩ where
  basis := e
  equation τ j := by
    let C : Derivation ℂ A A →ₗ[A] P.sections :=
      { toFun v := P.connection.apply v (e j)
        map_add' _ _ := by rw [map_add,AddMonoidHom.add_apply]
        map_smul' _ _ := by rw [map_smul,AddMonoidHom.smul_apply]; rfl }
    have hc : ∀ i, C (d i) = ∑ l, Variation.matrix P.connection d e i j l • e l :=
      fun i => Variation.basis_system P.connection d e i j
    change C τ = _
    conv_lhs => rw [expand h τ]
    simp only [map_sum,map_smul,hc,Forms.matrix,Finset.sum_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]

end Coordinates

end
end SharpPeriods.SpecializationModules
