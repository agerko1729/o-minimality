module

public import PeriodLocalPeriods.Patch

@[expose] public section

/-!
# Regular maps of affine tests induce maps of scheme pairs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

open CategoryTheory.Limits

namespace Patch

variable {S X Y : Space} (V U : Patch S)

/-- A regular map between affine tests over the same base. -/
structure Map where
  hom : U.ring →ₐ[ℂ] V.ring
  overBase : specMap hom ≫ U.enter = V.enter

namespace Map

variable {V U} (h : Map V U)

abbrev parameter (t : V.parameter) : U.parameter := along (specMap h.hom) t

theorem parameter_eq (t : V.parameter) : U.base (h.parameter t) = V.base t := by
  change (t ≫ specMap h.hom) ≫ U.enter = t ≫ V.enter
  rw [Category.assoc,h.overBase]

variable (p : X ⟶ S)

def morphism : V.total p ⟶ U.total p :=
  join p U.enter (pr₁ p V.enter) (pr₂ p V.enter ≫ specMap h.hom)
    (by rw [Category.assoc,h.overBase, Schemes.square])

theorem left : h.morphism p ≫ pr₁ p U.enter = pr₁ p V.enter := join_fst _ _ _ _ _

theorem right : h.morphism p ≫ U.projection p = V.projection p ≫ specMap h.hom := join_snd _ _ _ _ _

theorem square (f : Y ⟶ X) : V.mark p f ≫ h.morphism p = h.morphism (f ≫ p) ≫ U.mark p f := by
  apply pull_ext
  · rw [Category.assoc,Category.assoc,h.left,Patch.mark,Patch.mark,pullMap_fst,pullMap_fst,← Category.assoc,h.left]
  change _ ≫ U.projection p = _ ≫ U.projection p
  rw [Category.assoc,Category.assoc,h.right,← Category.assoc]
  change (pullMap p V.enter f ≫ pr₂ p V.enter) ≫ _ = _ ≫ pullMap p U.enter f ≫ pr₂ p U.enter
  rw [pullMap_snd,pullMap_snd]
  exact (h.right _).symm

end Map
end Patch
end SharpPeriods.LocalPeriods
