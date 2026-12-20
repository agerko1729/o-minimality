module

public import PeriodGeometricProducts.Affine
public import PeriodGeometricLanguage

@[expose] public section

/-!
# Smooth absolute affine families and scalar periods on actual product strata
-/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.GeometricProducts

open GeometricPeriods GeometricStrata RelativeBetti.Geometric
variable {S X Y : Schemes.Space} (p : X ⟶ S) (i : Y ⟶ X)

structure Absolute (p : X ⟶ S) (_i : Y ⟶ X) : Prop where
  affine : IsAffineHom p.left
  smooth : Smooth p.left
  empty : IsEmpty Y.left

theorem Absolute.pull (h : Absolute p i) {V : Schemes.Space} (u : V ⟶ S) :
    Absolute (Schemes.pr₂ p u) (Schemes.pullMap p u i) := by
  let _ := h.empty
  exact ⟨MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback p.left u.left) h.affine,
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback p.left u.left) h.smooth,
    ⟨fun x => isEmptyElim ((Schemes.pr₁ (i ≫ p) u).left x)⟩⟩

theorem sphere {a n q : ℕ} (P : Sphere.System a n q) : Absolute (AlgSphere.proj P) (AlgSphere.mark P) :=
  ⟨isAffineHom_of_isAffine _,AlgSphere.smooth_family P,
    PrimeSpectrum.isEmpty_iff_subsingleton.mpr inferInstance⟩

/-- Only smooth affine absolute families, trivialized as a whole over
each small neighborhood of a pure-dimensional smooth affine base. -/
def selection : Selection := fun {S _ P} D =>
  GeometricLanguage.canonical D ∧ IsAffine S.left ∧ Absolute P.p P.i ∧ P.space.Trivializes

abbrev periods := GeometricScalar.language selection

variable [Smooth S.hom] [CompactSpace S.left] (P : Pair S) (L : Piece S) (h : Supports P.p P.i L.support)

def compatible : GeometricComparison.Compatible P (family P.p P.i P.degree L h) L.enter :=
  ⟨lin P.p P.i P.degree L.enter,fun γ a b he => (Schemes.base_travels P.p P.i P.degree L.enter γ a b).mp he⟩

theorem canonical (hp : Absolute P.p P.i) (hw : Whole P.p P.i L.support)
    (d : ℕ) (hd : SmoothOfRelativeDimension d L.space.hom) :
    selection (PerversePeriods.canonical (family P.p P.i P.degree L h) d).image :=
  ⟨⟨d,⟨inferInstance,hd⟩,rfl⟩,inferInstance,hp.pull _ _ L.enter,
    (hw.restricted _ _ L.enter).trivializes _ _⟩

end SharpPeriods.GeometricProducts
