module

public import PeriodSpecializationEtale.Sequence

@[expose] public section

/-!
# Smooth affine graph restrictions by iterated hypersurface sections
-/

namespace SharpPeriods.SpecializationEtale

open KaehlerDifferential Function

set_option autoImplicit false

noncomputable section

/-!
## Lifting every tangent field to an ambient field killing the equation
-/

section Tangent

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] [Algebra.FormallySmooth k A]
  (g : A) (n : Derivation k A A) (hn : n g = 1)

include hn in
theorem lift_field (d : Derivation k (Cut g) (Cut g)) :
    ∃ v : Derivation k A A, v g = 0 ∧ ∀ x, project k g (v x) = d (project k g x) := by
  let s := Algebra.linearMap A (Cut g)
  let e := d.compAlgebraMap A
  obtain ⟨h,hh⟩ := Module.projective_lifting_property s e.liftKaehlerDifferential
    (project_surjective (k := k) g)
  let w := h.compDer (D k A)
  have hw : ∀ x, project k g (w x) = d (project k g x) := by
    intro x
    change (s.comp h) (D k A x) = e x
    rw [hh,Derivation.liftKaehlerDifferential_comp_D]
  have hz : project k g (w g) = 0 := by rw [hw,project_self,map_zero]
  refine ⟨w - w g • n,?_,fun x => ?_⟩
  · rw [Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,hn,mul_one,sub_self]
  · rw [Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,map_sub,map_mul,hz,zero_mul,sub_zero,hw]

end Tangent

/-!
## Smooth affine graph restrictions by iterated hypersurface sections
-/

section Theorem

structure Claims : Prop where
  coordinates :
    ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
      (n : ℕ) (t : Fin n → A) (d : Fin n → Derivation k A A),
      (∀ i j, d i (t j) = if i=j then 1 else 0) →
      Submodule.span A (Set.range fun j => D k A (t j)) = ⊤ →
      (MvPolynomial.aeval t : MvPolynomial (Fin n) k →ₐ[k] A).toRingHom.Etale
  graphs :
    ∀ (k A B : Type) [Field k] [CharZero k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
      [Algebra.Smooth k A] [Algebra.Smooth k B] (f : A →ₐ[k] B) (n : ℕ) (_ : Frame k A (Fin n)),
      Sequence ((graphPoint f).restrictScalars k) n ∧
        ((graphPoint f).restrictScalars k).comp Algebra.TensorProduct.includeRight = f
  tangents :
    ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] [Algebra.FormallySmooth k A]
      (g : A) (n : Derivation k A A), n g = 1 →
      ∀ d : Derivation k (Cut g) (Cut g),
        ∃ v : Derivation k A A, v g = 0 ∧ ∀ x, project k g (v x) = d (project k g x)

theorem verified : Claims where
  coordinates _ _ _ _ _ _ _ t d hd hs := etale t d hd hs
  graphs _ _ _ _ _ _ _ _ _ _ _ f _ F := ⟨graph_sequence f F,graph_comp f⟩
  tangents _ _ _ _ _ _ g n hn d := lift_field g n hn d

end Theorem

end
end SharpPeriods.SpecializationEtale
