module

public import PeriodSpecializationBoundary.Trait

@[expose] public section

/-!
# Curve tests, including infinity, from rational specialization
-/

namespace SharpPeriods.SpecializationBoundary

open FormalConnection SharpPeriods.Lattice Nearby SpecializationModules SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## The curve test from affine specialization operations
-/

section Test

theorem pull_comp {A B R L : Type} [CommRing A] [CommRing B] [CommRing R] [Field L]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L]
    (T : CurveTest.Trait ℂ R L) {n r : ℕ} (S : Forms A n r) (j : A →ₐ[ℂ] B) (f : B →ₐ[ℂ] L) :
    T.pull S.u S.Y (f.comp j).toRingHom = T.pull (S.pull j).u (S.pull j).Y f.toRingHom :=
  congrArg T.euler (show T.matrix S.u S.Y (f.comp j).toRingHom =
    T.matrix (S.pull j).u (S.pull j).Y f.toRingHom from rfl)

variable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
  {C : Class} (h : Boundary C) {P : Differential A} {n r k : ℕ} {S : Forms A n r}

include h in
/-- The generic map to the given affine chart can have poles at the
chosen place. The extension operation is applied on a curve chart. -/
theorem test (hp : Admitted C P k) (F : Frame ℂ A (Fin k)) (M : Model P S) :
    CurveTest.Test S.u S.Y := by
  intro R L _ _ _ _ _ _ _ _ _ T f
  obtain ⟨X,j,rfl⟩ := SpecializationTraits.realize T f
  have he : Coordinate X.coordinate := X.etale
  have : Algebra.Smooth ℂ (SpecializationTraits.puncture T X) := he.away.smooth
  obtain ⟨Q,hq,⟨N⟩⟩ := hp.models F M j
  have := N.finite
  rw [pull_comp T S]
  exact at_trait T X (S := S.pull j) N (h.extend X.coordinate he Q hq)

include h in
theorem operation_test (ho : Operations C) (hp : C P) (F : Frame ℂ A (Fin k)) (M : Model P S) :
    CurveTest.Test S.u S.Y :=
  test h (ho.admitted hp M k) F M

include h in
theorem coordinate_test (ho : Operations C) (hp : C P) {t : Fin n → A} {d : Fin n → Derivation ℂ A A}
    (hc : Variation.Coordinates t d) (e : Module.Basis (Fin r) A P.sections) :
    CurveTest.Test t (Variation.matrix P.connection d e) :=
  operation_test (S := ⟨t,Variation.matrix P.connection d e⟩) h ho hp ((Frame.space ℂ (Fin n)).transport (MvPolynomial.aeval t)
    (SpecializationModules.etale hc)) (model hc P e)

end Test

/-!
## Curve tests, including infinity, from rational specialization
-/

section Theorem

structure Claims : Prop where
  interval : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g : A) (h : Coordinate g)
    (P : Differential (Open g)) [Module.Finite (Open g) P.sections], Across h P →
      letI := Module.compHom P.sections (algebraMap A (Open g))
      Nonempty (Nearby.Interval (localEuler h P))
  finite_test : ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    (C : Class) (P : Differential A) (k n r : ℕ) (S : Forms A n r),
      Boundary C → Admitted C P k → Frame ℂ A (Fin k) → Model P S → CurveTest.Test S.u S.Y
  operations : ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    (C : Class) (P : Differential A) (n r : ℕ) (t : Fin n → A) (d : Fin n → Derivation ℂ A A)
    (e : Module.Basis (Fin r) A P.sections), Operations C → Boundary C → C P →
      Variation.Coordinates t d → CurveTest.Test t (Variation.matrix P.connection d e)

theorem verified : Claims where
  interval _ _ _ _ _ _ _ h := h.interval
  finite_test _ _ _ _ _ _ _ _ _ _ h hp F M := test h hp F M
  operations _ _ _ _ _ _ _ _ _ _ e h hb hp hc := coordinate_test hb h hp hc e

end Theorem

end
end SharpPeriods.SpecializationBoundary
