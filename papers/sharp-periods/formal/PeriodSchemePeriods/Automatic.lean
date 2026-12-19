module

public import PeriodSchemePeriods.CoverMap
public import PeriodSchemes.Local

@[expose] public section

/-!
# The actual pulled-back open cover and its affine regions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open CategoryTheory.Limits

variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {X Y : Space} (p : X ⟶ affine K) (f : Y ⟶ X) (C : Cover X m) (u : K →ₐ[ℂ] L)

namespace Pulled

instance : IsAffineHom (pr₁ p (specMap u)).left := by
  have hu : IsAffineHom (specMap u).left := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback p.left (specMap u).left).flip hu

def chart (i : Fin m) : Chart (pull p (specMap u)) :=
  Chart.fromOpen _ ((isAffineOpen_opensRange (C.chart i).enter.left).preimage (pr₁ p (specMap u)).left)

theorem support (i : Fin m) :
    (chart p C u i).support = (pr₁ p (specMap u)).left ⁻¹' (C.chart i).support :=
  Chart.support_open_eq _ _

/-- The pulled-back cover uses exactly the original labels. -/
def cover : Cover (pull p (specMap u)) m where
  chart := chart p C u
  covers x := by
    obtain ⟨i,hi⟩ := C.covers ((pr₁ p (specMap u)).left x)
    exact ⟨i,(support p C u i).superset hi⟩

def morphism : CoverMap p f C (pr₂ p (specMap u)) (pullMap p (specMap u) f) (cover p C u) u where
  proj := pr₁ p (specMap u)
  rel := pr₁ (f ≫ p) (specMap u)
  slot := square _ _
  pair := pullMap_fst _ _ _
  inside i := (support p C u i).subset

variable [Algebra.FiniteType ℂ L] [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]

def regions : Regions (cover p C u) (pullMap p (specMap u) f) :=
  letI := locallyFinite (pr₂ p (specMap u))
  letI := separated (pr₂ p (specMap u))
  (cover p C u).regions _

end Pulled
end SharpPeriods.Schemes
