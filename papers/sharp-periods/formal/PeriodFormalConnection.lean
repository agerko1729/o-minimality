module

public import PeriodFormalConnection.Intrinsic
public import PeriodCoverIndependence.Canonical

@[expose] public section

/-! # A cover-independent flat connection on scheme pairs -/

noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open SharpPeriods.Schemes SharpPeriods.CoverIndependence
namespace SharpPeriods.FormalConnection

variable {X Y : Space} {b : Y ⟶ X} {l m : ℕ} {C : Cover X l} {D : Cover X m}
    (T : Regions C b) (V : Regions D b) (Z : Regions (both C D) b)
    {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K) (k : ℕ) (τ : Derivation ℂ K K)

def scheme : Flat K (Homotopy.Cohomology (T.covering p) k) := gauss (T.covering p) k

theorem refines {a : Fin m → Fin l} (h : Refines a C D) (x : Homotopy.Cohomology (T.covering p) k) :
    (scheme V p k).apply τ (h.act T V p k x) = h.act T V p k ((scheme T p k).apply τ x) :=
  horizontal τ a (h.hom T V p) x

theorem enlarged (x : Homotopy.Cohomology (T.covering p) k) :
    (scheme V p k).apply τ (compareVia T V Z p k x) = compareVia T V Z p k ((scheme T p k).apply τ x) := by
  let L := (first C D).refines
  let R := (second C D).refines
  obtain ⟨y,rfl⟩ := ((first C D).bijective Z T p (Fin.castAdd_injective _ _) k).2 x
  rw [via_from L R,refines,refines,via_from L R]

variable [LocallyOfFiniteType X.hom] [IsAffineHom (pullback.diagonal X.hom)] [IsClosedImmersion b.left]

theorem independent (x : Homotopy.Cohomology (T.covering p) k) :
    (scheme V p k).apply τ (compare T V p k x) = compare T V p k ((scheme T p k).apply τ x) :=
  enlarged T V _ p k τ x

/-- The Leibniz rule, zero curvature and horizontality of the
canonical comparison on the actual scheme pair. -/
theorem verified (x : Homotopy.Cohomology (T.covering p) k) :
    (∀ c : K, (scheme T p k).apply τ (c • x) = τ c • x + c • (scheme T p k).apply τ x) ∧
    (∀ σ ρ : Derivation ℂ K K, (∀ a, ρ a = τ (σ a) - σ (τ a)) →
      (scheme T p k).apply ρ x = (scheme T p k).apply τ ((scheme T p k).apply σ x) -
        (scheme T p k).apply σ ((scheme T p k).apply τ x)) ∧
    (scheme V p k).apply τ (compare T V p k x) = compare T V p k ((scheme T p k).apply τ x) :=
  ⟨fun c => (scheme T p k).leibniz τ c x,fun σ ρ h => (scheme T p k).bracket τ σ ρ h x,
    independent T V p k τ x⟩

end SharpPeriods.FormalConnection
