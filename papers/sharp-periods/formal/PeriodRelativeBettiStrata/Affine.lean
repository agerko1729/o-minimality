module

public import PeriodRelativeBettiStrata.Simultaneous
public import PeriodRelativeBettiStrata.Incidence

@[expose] public section

/-!
# Parametric isotopy of labeled affine complex fibers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set unitInterval
open scoped Classical AffineRings

variable {A R : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] {J Y : Type} [Fintype J]
  (d : J → A) (c : J → R) (u : Pt A → Y) (φ : Y → Pt R)

def Preserves {B : Type} [TopologicalSpace B] {u : Pt A → Y} {a : B × I → Y}
    (w : Finset A) (F : Isotopy u a) := ∀ p z, Same w z.val (F.e p z).val

theorem fiber_motion (eqn : ∀ z y, u z = y ↔ ∀ j, z (d j) = φ y (c j)) (w : Finset A) :
    ∃ T : Finset R, ∀ (B : Type) [MetricSpace B] (a : B × I → Y),
      Continuous (φ ∘ a) → (∀ p q, Same T (φ (a p)) (φ (a q))) →
      ∃ F : Isotopy u a, Preserves w F := by
  let E := AffineRings.affine A
  obtain ⟨s,hs⟩ := incidence E d c u φ eqn w
  obtain ⟨T,hT⟩ := simultaneous _ s
  refine ⟨T,fun B _ a ha ht => ?_⟩
  obtain ⟨G,hG,hg⟩ := hT B (φ ∘ a) ha ht
  have he (p : B × I) (v) := hs _ _ _ _ (hg p.1 p.2 v)
  obtain ⟨F,hF⟩ := Isotopy.restrict (Schemes.coords E) G (coord_continuous E)
    (Schemes.coords_inj E) (coord_reflect E) hG (fun p v => (he p v).1)
  exact ⟨F,fun p z => (he p _).2 _ _ rfl (hF p z)⟩

/-- One finite list of tests on the base controls all fibers and
all the given labels on the total space. There are no smoothness,
properness, or finiteness assumptions on the fibers. -/
theorem affine (f : R →ₐ[ℂ] A) (w : Finset A) :
    ∃ T : Finset R, ∀ (B : Type) [MetricSpace B] (a : B × I → Pt R),
      Continuous a → (∀ p q, Same T (a p) (a q)) →
      ∃ F : Isotopy (fun x : Pt A => x.comp f) a, Preserves w F := by
  let D := AffineRings.affine R
  exact fiber_motion (f ∘ D.gen) D.gen (fun x : Pt A => x.comp f) id (fun z y =>
    ⟨fun h j => DFunLike.congr_fun h (D.gen j),fun h => Schemes.coords_inj D (funext h)⟩) w

end SharpPeriods.RelativeBetti.Strata
