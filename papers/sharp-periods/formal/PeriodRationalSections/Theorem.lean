module

public import PeriodRationalSections.Horizontal

@[expose] public section

/-!
# Algebraization of horizontal analytic vectors with definable graphs
-/

namespace SharpPeriods.RationalSections

open Set Function Filter RationalEtale RationalFunctions

set_option autoImplicit false

noncomputable section

open scoped Classical
variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R] {n : ℕ} {ι : Type} [Fintype ι]
  {t : Fin n → R} {B : Fin n → ι → ι → R} {f : ι → Pt R → ℂ}
  {d : Fin n → Derivation ℂ R R} (hc : Variation.Coordinates t d) (h : Horizontal t B f)

def Recovers (f : ι → Pt R → ℂ) (v : ι → R) := ∀ i x, f i x = x (v i)

def Equation (d : Fin n → Derivation ℂ R R) (B : Fin n → ι → ι → R) (v : ι → R) :=
  ∀ i j, d i (v j) = ∑ k, B i j k * v k

include hc h in
theorem equation {v : ι → R} (hv : Recovers f v) : Equation d B v := by
  intro i j
  apply coordinate_ext hc
  intro x
  obtain ⟨u,hu⟩ := h x
  rw [← Local.regular hc u i,← funext (hv j),(hu j).2 i,map_sum]
  exact Finset.sum_congr rfl (fun k _ => by rw [map_mul,hv])

include hc h in
theorem algebraic_of_generic (hg : ∀ j, Generic t (f j)) : ∃! v, Recovers f v ∧ Equation d B v := by
  choose v hv using remove hc h hg
  refine ⟨v,⟨hv,equation hc h hv⟩,fun u hu => funext fun j => ?_⟩
  exact coordinate_ext hc (fun x => (hu.1 j x).symm.trans (hv j x))

include hc h in
theorem algebraic {E : AffineRings.Affine R} (hf : ∀ j, Defined E (f j)) : ∃! v, Recovers f v ∧ Equation d B v :=
  algebraic_of_generic hc h fun j => generic (SpecializationModules.etale hc) (hf j) (h.analytic j)

structure Claims : Prop where
  scalar : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (k : ℕ) (u : Fin k → A),
    (read u).toRingHom.Etale → ∀ (E : AffineRings.Affine A) (g : Pt A → ℂ),
    Defined E g → Holomorphic u g → Generic u g
  horizontal : ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] (k : ℕ) (J : Type) [Fintype J]
    (u : Fin k → A) (d' : Fin k → Derivation ℂ A A) (M : Fin k → J → J → A) (g : J → Pt A → ℂ)
    (E : AffineRings.Affine A), Variation.Coordinates u d' → Horizontal u M g → (∀ j, Defined E (g j)) →
      ∃! v, Recovers g v ∧ Equation d' M v

theorem verified : Claims where
  scalar _ _ _ _ _ he _ _ hh ha := generic he hh ha
  horizontal _ _ _ _ _ _ _ _ _ _ _ _ hc h hf := algebraic hc h hf

end
end SharpPeriods.RationalSections
