module

public import PeriodSpecializationStrata.Objects

@[expose] public section

/-!
# Finite disjoint smooth strata for holonomic specialization categories
-/

namespace SharpPeriods.SpecializationStrata

open Function

set_option autoImplicit false

noncomputable section

/-!
## Basis independence of rational exponents on the affine partition
-/

section Test

open SpecializationEtale SpecializationModules SpecializationCategory

variable {A : Type} [CommRing A] [Algebra ℂ A] {D : SpecializationCategory.Family}
  {ι : Type} {P : ι → Differential A} {W : Piece A} (h : Ordinary D P W.map)
  {k : ℕ} (F : Frame ℂ A (Fin k)) (i : ι) {Q : Differential W.B} (hq : Pullback W.map (P i) Q)
include h F i hq

theorem Ordinary.realizes : Realized D Q ∧ ∃ r, Nonempty (Module.Basis (Fin r) W.B Q.sections) := by
  obtain ⟨Y,hy,hp,r,⟨e⟩⟩ := h i
  obtain ⟨g⟩ := unique F hq hp
  exact ⟨⟨Y,hy,⟨g⟩⟩,r,⟨e.map g.map.symm⟩⟩

theorem Ordinary.test (H : SpecializationCategory.Operations D) {n r : ℕ} {t : Fin n → W.B}
    {d : Fin n → Derivation ℂ W.B W.B} (hc : Variation.Coordinates t d)
    (e : Module.Basis (Fin r) W.B Q.sections) :
    CurveTest.Test t (Variation.matrix Q.connection d e) :=
  (Stratum.initial (h.realizes F i hq).1).test H W.frame
    (S := ⟨t,Variation.matrix Q.connection d e⟩) (model hc Q e)

omit h F i hq in
theorem Ordinary.systems (H : SpecializationCategory.Operations D) (ho : Ordinary D P W.map) (j : ι) :
    ∃ (Q : Differential W.B) (r : ℕ) (e : Module.Basis (Fin r) W.B Q.sections),
      Member D Q ∧ Pullback W.map (P j) Q ∧ CurveTest.Test W.frame.u (Variation.matrix Q.connection W.frame.dual e) := by
  obtain ⟨Q,hq,hp,r,⟨e⟩⟩ := ho j
  exact ⟨Q,r,e,hq,hp,(Stratum.initial (realized hq)).test H W.frame
    (S := ⟨W.frame.u,Variation.matrix Q.connection W.frame.dual e⟩) (model W.coordinates Q e)⟩

end Test

/-!
## Finite disjoint smooth strata for holonomic specialization categories
-/

section Claims

open SpecializationEtale SpecializationModules SpecializationCategory

structure Claims : Prop where
  partition : ∀ (D : SpecializationCategory.Family) (_ : SpecializationCategory.Operations D)
    (_ : Holonomic D) (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] (k : ℕ)
    (_ : Frame ℂ A (Fin k)) (ι : Type) [Finite ι] (P : ι → Differential A) (_ : ∀ i, Stratum D (P i))
    (I : Ideal A) (f : A), Nonempty (SpecializationStrata.Family (Ordinary D P) (region I f))
  test : ∀ (D : SpecializationCategory.Family) (_ : SpecializationCategory.Operations D)
    (A : Type) [CommRing A] [Algebra ℂ A] (k : ℕ) (_ : Frame ℂ A (Fin k)) (ι : Type)
    (P : ι → Differential A) (W : Piece A) (_ : Ordinary D P W.map) (i : ι)
    (Q : Differential W.B) (_ : Pullback W.map (P i) Q),
      ∃ r, ∃ e : Module.Basis (Fin r) W.B Q.sections,
        CurveTest.Test W.frame.u (Variation.matrix Q.connection W.frame.dual e)

theorem verified : Claims where
  partition _ H h _ _ _ _ _ F _ _ _ hp I f := decompose H h.free F hp I f
  test _ H _ _ _ _ F _ _ W h i Q hq := by
    obtain ⟨_,r,⟨e⟩⟩ := h.realizes F i hq
    exact ⟨r,e,h.test F i hq H W.coordinates e⟩

end Claims

end
end SharpPeriods.SpecializationStrata
