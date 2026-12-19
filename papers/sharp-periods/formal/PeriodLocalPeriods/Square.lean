module

public import PeriodLocalPeriods.Adapt
public import PeriodLocalPeriods.Sections
public import PeriodSchemePeriods.Betti

@[expose] public section

/-!
# Naturality of the comparison with a common categorical fiber
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

open Cycles.Transport
variable {S X Y : Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X)
  (U : Patch S) (t : U.parameter) {s : Point S} (e : U.base t = s)

/-- The comparison to a fixed common fiber, keeping track of
the identification of the two base points. -/
def land : actual (U.projection p) (U.mark p f) t ⟶ actual p f s :=
  e ▸ (Canonical.comparison p f U.enter t).hom

theorem land_fac (x : Point (fiber (U.projection p) t)) :
    along (inclusion p s) ((land p f U t e).hom.right x) =
      along (pr₁ p U.enter) (along (inclusion (U.projection p) t) x) := by
  subst s
  exact Canonical.point_fac p U.enter t x

def arrive (k : ℕ) := ((singular k).map (land p f U t e)).hom

theorem arrive_apply (k : ℕ) (x : betti (U.projection p) (U.mark p f) t k) :
    arrive p f U t e k x = e ▸ compare p f U t k x := by
  subst s
  rfl

theorem value_at (A : Atlas p f U) {k : ℕ} (z : A.Classes k) (x : betti (U.projection p) (U.mark p f) t k) :
    (show Dual p f k s from e ▸ A.value z t) (arrive p f U t e k x) = A.regions.period (U.projection p) A.layout z t x := by
  subst s
  exact A.value_eq z t x

namespace Patch.Map

variable {U} {V : Patch S} (h : Map V U) {m : ℕ} (C : Cover (U.total p) m) (b : V.parameter)

theorem commutes :
    (h.covered p C f).onPair b ≫ land p f U (h.parameter b) (h.parameter_eq b) = land p f V b rfl := by
  apply pair_ext
  ext x
  change Point (fiber (V.projection p) b) at x
  apply (fiberHomeo p (V.base b)).injective
  apply Subtype.ext
  change along (inclusion p (V.base b))
      ((land p f U (h.parameter b) (h.parameter_eq b)).hom.right
        (along ((h.covered p C f).fiberMorphism b) x)) =
      along (inclusion p (V.base b)) ((land p f V b rfl).hom.right x)
  rw [land_fac,land_fac]
  have he := (h.covered p C f).applies b x
  change along (inclusion (U.projection p) (h.parameter b))
    (along ((h.covered p C f).fiberMorphism b) x) = along (h.morphism p) (along (inclusion (V.projection p) b) x) at he
  rw [he]
  change (_ ≫ h.morphism p) ≫ pr₁ p U.enter = _ ≫ pr₁ p V.enter
  rw [Category.assoc,h.left]

theorem pushes (k : ℕ) (x : betti (V.projection p) (V.mark p f) b k) :
    arrive p f U (h.parameter b) (h.parameter_eq b) k ((h.covered p C f).push b k x) = compare p f V b k x := by
  have hh := congrArg (singular k).map (h.commutes p f C b)
  rw [Functor.map_comp] at hh
  exact ConcreteCategory.congr_hom hh x

end Patch.Map
end SharpPeriods.LocalPeriods
