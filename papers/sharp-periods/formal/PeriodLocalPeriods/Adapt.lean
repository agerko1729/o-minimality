module

public import PeriodLocalPeriods.Map
public import PeriodSchemePeriods.CoverMap

@[expose] public section

/-!
# The induced affine map and its compatible inverse-image charts
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

open CategoryTheory.Limits
namespace Patch.Map

variable {S X Y : Space} {V U : Patch S} (h : Map V U) (p : X ⟶ S)

theorem pullback : IsPullback (h.morphism p).left (V.projection p).left (U.projection p).left (specMap h.hom).left := by
  have he : (h.morphism p).left ≫ (pr₁ p U.enter).left = (pr₁ p V.enter).left :=
    congrArg Over.Hom.left (h.left p)
  have hb : (specMap h.hom).left ≫ U.enter.left = V.enter.left := congrArg Over.Hom.left h.overBase
  have h' : IsPullback ((h.morphism p).left ≫ (pr₁ p U.enter).left) (V.projection p).left
      p.left ((specMap h.hom).left ≫ U.enter.left) := by
    rw [he,hb]
    exact IsPullback.of_hasPullback _ _
  exact h'.of_right (congrArg Over.Hom.left (h.right p)) (IsPullback.of_hasPullback _ _)

instance : IsAffineHom (h.morphism p).left := by
  have hh : IsAffineHom (specMap h.hom).left := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) (h.pullback p).flip hh

variable {m : ℕ} (C : Cover (U.total p) m)

def chart (i : Fin m) : Chart (V.total p) :=
  Chart.fromOpen _ ((isAffineOpen_opensRange (C.chart i).enter.left).preimage (h.morphism p).left)

theorem support (i : Fin m) :
    (h.chart p C i).support = (h.morphism p).left ⁻¹' (C.chart i).support :=
  Chart.support_open_eq _ _

def cover : Cover (V.total p) m where
  chart := h.chart p C
  covers x := by
    obtain ⟨i,hi⟩ := C.covers ((h.morphism p).left x)
    exact ⟨i,(h.support p C i).superset hi⟩

def covered (f : Y ⟶ X) : CoverMap (U.projection p) (U.mark p f) C
    (V.projection p) (V.mark p f) (h.cover p C) h.hom where
  proj := h.morphism p
  rel := h.morphism (f ≫ p)
  slot := h.right p
  pair := h.square p f
  inside i := (h.support p C i).subset

end Patch.Map
end SharpPeriods.LocalPeriods
