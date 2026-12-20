module

public import PeriodSpecializationDimension.Elimination
public import PeriodSpecializationEtale.Frame
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat

@[expose] public section

/-!
# Dimension and elimination on a smooth cotangent chart
-/

namespace SharpPeriods.SpecializationDimension

open Function

set_option autoImplicit false

noncomputable section

/-!
## Independent affine coordinates bound the characteristic dimension
-/

section Coordinate

open SpecializationEtale

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    [Nontrivial A] {n : ℕ} (F : Frame k A (Fin n))

theorem embedding : Injective (MvPolynomial.aeval F.u : MvPolynomial (Fin n) k →ₐ[k] A) := by
  let f := (MvPolynomial.aeval F.u : MvPolynomial (Fin n) k →ₐ[k] A)
  let : Algebra (MvPolynomial (Fin n) k) A := f.toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin n) k) A := etale F.u F.dual F.acts F.span
  apply (injective_iff_map_eq_zero f).mpr
  intro p hp
  have hz : p • (1 : A) = 0 := (Algebra.smul_def _ _).trans ((mul_one _).trans hp)
  exact (smul_eq_zero.mp hz).resolve_right one_ne_zero

include F in
theorem cotangent (I : Ideal (MvPolynomial (Fin n) A))
    (h : ringKrullDim (MvPolynomial (Fin n) A ⧸ I) ≤ n) (i : Fin n) :
    ∃ q : Polynomial A, q ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X i) q ∈ I := by
  let B := MvPolynomial (Fin n) A
  have : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  let f : Polynomial A →ₐ[k] B := (Polynomial.aeval (MvPolynomial.X i)).restrictScalars k
  obtain ⟨p,hp,he⟩ := relation (MvPolynomial.aeval F.u) (embedding F) h ((Ideal.Quotient.mkₐ k I).comp f)
  exact ⟨p,hp,Ideal.Quotient.eq_zero_iff_mem.mp he⟩

end Coordinate

/-!
## Dimension and elimination on a smooth cotangent chart
-/

section Proof

open SpecializationEtale

structure Claims : Prop where
  embedded : ∀ (k B : Type) [Field k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    (n : ℕ) (f : MvPolynomial (Fin n) k →ₐ[k] B), Injective f → n ≤ ringKrullDim B
  symbol : ∀ (k A : Type) [Field k] [CommRing A] [Nontrivial A] [Algebra k A] [Algebra.Smooth k A]
    (n : ℕ) (_ : Frame k A (Fin n)) (I : Ideal (MvPolynomial (Fin n) A)),
    ringKrullDim (MvPolynomial (Fin n) A ⧸ I) ≤ n → ∀ i : Fin n,
      ∃ q : Polynomial A, q ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X i) q ∈ I

theorem verified : Claims where
  embedded _ _ _ _ _ _ _ f h := lower f h
  symbol _ _ _ _ _ _ _ _ F I h i := cotangent F I h i

end Proof

end
end SharpPeriods.SpecializationDimension
