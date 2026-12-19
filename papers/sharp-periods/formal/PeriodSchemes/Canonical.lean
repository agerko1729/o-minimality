module

public import PeriodSchemes.Constant
public import PeriodSchemes.Pull

@[expose] public section

/-!
# The canonical isomorphism of scheme fibers under base change
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

namespace Canonical

variable {X S T : Space} (p : X ⟶ S) (u : T ⟶ S) (s : Point T)

abbrev L := fiber (pr₂ p u) s
abbrev R := fiber p (along u s)
abbrev liftL := inclusion (pr₂ p u) s
abbrev liftR := inclusion p (along u s)

def proj : L p u s ⟶ R p u s :=
  toFiber _ _ (liftL p u s ≫ pr₁ p u) (by
    rw [Category.assoc,square,← Category.assoc,fiber_constant,from_constant])

theorem proj_fac : proj p u s ≫ liftR p u s = liftL p u s ≫ pr₁ p u := toFiber_fac _ _ _ _

def inner : R p u s ⟶ pull p u :=
  join p u (liftR p u s) (constant _ s) ((fiber_constant _ _).trans (from_constant _ _).symm)

def inv : R p u s ⟶ L p u s :=
  toFiber _ _ (inner p u s) (join_snd _ _ _ _ _)

theorem inv_fac : inv p u s ≫ liftL p u s ≫ pr₁ p u = liftR p u s := by
  rw [← Category.assoc,show inv p u s ≫ liftL p u s = inner p u s from toFiber_fac _ _ _ _]
  exact join_fst _ _ _ _ _

theorem ext {Y : Space} {v w : Y ⟶ L p u s} (h : v ≫ liftL p u s ≫ pr₁ p u = w ≫ liftL p u s ≫ pr₁ p u) :
    v = w := by
  apply fiber_ext
  apply pull_ext p u
  · rwa [Category.assoc,Category.assoc]
  rw [Category.assoc,Category.assoc,fiber_constant,into_constant,into_constant]

/-- The canonical algebraic isomorphism of the
scheme-theoretic fibers after a parameter change. -/
def iso : L p u s ≅ R p u s where
  hom := proj p u s
  inv := inv p u s
  hom_inv_id := by
    apply ext p u s
    rw [Category.assoc,inv_fac,proj_fac,Category.id_comp]
  inv_hom_id := by
    apply fiber_ext
    rw [Category.assoc,proj_fac,inv_fac,Category.id_comp]

end Canonical
end SharpPeriods.Schemes
