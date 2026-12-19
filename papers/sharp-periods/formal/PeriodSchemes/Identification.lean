module

public import PeriodSchemes.Canonical
public import PeriodSchemes.Transport

@[expose] public section

/-!
# Intrinsic singular comparison induced by the canonical algebraic fiber isomorphism
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cycles.Transport

def pointHomeo {X Y : Space} (e : X ≅ Y) : Point X ≃ₜ Point Y where
  toFun := along e.hom
  invFun := along e.inv
  left_inv x := by unfold along; rw [Category.assoc,e.hom_inv_id,Category.comp_id]
  right_inv y := by unfold along; rw [Category.assoc,e.inv_hom_id,Category.comp_id]
  continuous_toFun := continuous_along _
  continuous_invFun := continuous_along _

namespace Canonical

variable {X Y S T : Space} (p : X ⟶ S) (f : Y ⟶ X) (u : T ⟶ S) (s : Point T)
  [IsClosedImmersion s.left] [IsClosedImmersion (along u s).left]

omit [IsClosedImmersion s.left] [IsClosedImmersion (along u s).left] in
theorem point_fac (x : Point (L p u s)) :
    along (liftR p u s) (pointHomeo (iso p u s) x) = along (pr₁ p u) (along (liftL p u s) x) := by
  change (x ≫ proj p u s) ≫ liftR p u s = (x ≫ liftL p u s) ≫ pr₁ p u
  rw [Category.assoc,Category.assoc,proj_fac]

theorem relative (x : Point (L p u s)) :
    x ∈ range (along (fiberMap (pr₂ p u) s (pullMap p u f))) ↔
      pointHomeo (iso p u s) x ∈ range (along (fiberMap p (along u s) f)) := by
  rw [fiber_mem,pull_mem,fiber_mem,point_fac]

def comparison : actual (pr₂ p u) (pullMap p u f) s ≅ actual p f (along u s) :=
  ofHomeomorph (pointHomeo (iso p u s)) (relative p f u s)

theorem comm :
    (comparison p f u s).hom ≫ (pointIso p f (along u s)).hom =
      (pointIso (pr₂ p u) (pullMap p u f) s).hom ≫ ((geometric p f u).iso s).hom := by
  apply pair_ext
  ext x
  exact Subtype.ext (point_fac p u s x)

/-- The homology comparison used in transport is exactly the
map on singular homology of the canonical scheme isomorphism. -/
theorem rebase_eq (k : ℕ) (c : betti (pr₂ p u) (pullMap p u f) s k) :
    rebase p f k u s c = (singular k).map (comparison p f u s).hom c := by
  apply (identify p f (along u s) k).injective
  simp only [rebase,Equiv.trans_apply,Equiv.apply_symm_apply]
  let H := singular k
  change (H.map (pointIso _ _ _).hom ≫ H.map ((geometric p f u).iso s).hom) c =
    (H.map (comparison p f u s).hom ≫ H.map (pointIso p f (along u s)).hom) c
  rw [← Functor.map_comp,← Functor.map_comp,comm]

end Canonical
end SharpPeriods.Schemes
