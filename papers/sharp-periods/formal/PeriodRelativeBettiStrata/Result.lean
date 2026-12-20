module

public import PeriodRelativeBettiStrata.Punctured

@[expose] public section

/-!
# Closed statements on simultaneous isotopy and affine fibers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set unitInterval Motion
open scoped Classical AffineRings

structure Claims : Prop where
  configurations : ∀ (B : Type) [MetricSpace B] (A : B × I → Config), Tracks A → ConstantCount A →
    ∀ n : ℕ, (∀ b, count A b ≤ n) → ∃ G : Action (B × I) ℂ, (∀ b, G.e (b,0) = Equiv.refl ℂ) ∧
      ∀ (D : B × I → Config), Tracks D → (∀ p, D p ⊆ A p) →
        ∀ b t, (D (b,0)).image (G.e (b,t)) = D (b,t)
  ambient : ∀ (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (m : ℕ) (s : Finset (vars R m)), ∃ T, Controls T s
  fibers : ∀ (R A : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (f : R →ₐ[ℂ] A) (w : Finset A),
    ∃ T : Finset R, ∀ (B : Type) [MetricSpace B] (a : B × I → Pt R),
      Continuous a → (∀ p q, Same T (a p) (a q)) →
      ∃ F : Isotopy (fun x : Pt A => x.comp f) a, Preserves w F
  punctured : ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (t : A) (w : Finset A),
    ∃ D, Good t w D ∧ ∀ (V : Set ℂ) [ContractibleSpace V], Disjoint V (D : Set ℂ) →
      ∀ z ∈ V, Inserts (coordinate t) V z

theorem verified : Claims where
  configurations _ _ _ h hc n hn := labeled h hc n hn
  ambient _ _ _ _ m s := simultaneous m s
  fibers _ _ _ _ _ _ _ _ f w := affine f w
  punctured _ _ _ _ t w := by
    obtain ⟨D,h⟩ := generic_line t w
    exact ⟨D,h,fun _ _ hv _ hz => h.inserts hv hz⟩

end SharpPeriods.RelativeBetti.Strata
