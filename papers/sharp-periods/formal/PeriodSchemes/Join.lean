module

public import PeriodSchemes.Near
public import PeriodSchemes.Test
public import PeriodSchemes.Pull

@[expose] public section

/-!
# Continuity of the joint lift on a family of affine charts
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings

variable {X S T : Space} (p : X ⟶ S) (u : T ⟶ S)
  {W : Type} [TopologicalSpace W] (z : W → Point (pull p u))

theorem continuous_fixed (U : Chart X) (V : Chart T) (M : Chart S)
    (g : affine U.ring ⟶ affine M.ring) (h : affine V.ring ⟶ affine M.ring)
    (hg : U.enter ≫ p = g ≫ M.enter) (hh : V.enter ≫ u = h ≫ M.enter)
    (x : C(W,Character U.ring)) (y : C(W,Character V.ring))
    (hx : ∀ w, U.map (x w) = along (pr₁ p u) (z w))
    (hy : ∀ w, V.map (y w) = along (pr₂ p u) (z w)) : Continuous z := by
  let a := specMap (Test.encode x)
  let b := specMap (Test.encode y)
  have hs : a ≫ g = b ≫ h := by
    apply Test.ext
    intro w
    apply along_inj M.enter
    unfold along applyAt
    rw [← Category.assoc (specMap (Test.eval w)) a,Test.evaluate,
      ← Category.assoc (specMap (Test.eval w)) b,Test.evaluate,
      Category.assoc,Category.assoc,← hg,← hh,← Category.assoc,← Category.assoc]
    change along p (U.map (x w)) = along u (V.map (y w))
    rw [hx,hy,square_apply]
  have hc : (a ≫ U.enter) ≫ p = (b ≫ V.enter) ≫ u := by
    rw [Category.assoc,Category.assoc,hg,hh,← Category.assoc,← Category.assoc,hs]
  let v := join p u (a ≫ U.enter) (b ≫ V.enter) hc
  have he : applyAt v ∘ Test.eval = z := by
    funext w
    apply pull_ext p u
    · change (specMap (Test.eval w) ≫ v) ≫ pr₁ p u = _
      rw [Category.assoc,show v ≫ pr₁ p u = a ≫ U.enter from join_fst _ _ _ _ _,← Category.assoc,Test.evaluate]
      exact hx w
    change (specMap (Test.eval w) ≫ v) ≫ pr₂ p u = _
    rw [Category.assoc,show v ≫ pr₂ p u = b ≫ V.enter from join_snd _ _ _ _ _,← Category.assoc,Test.evaluate]
    exact hy w
  rw [← he]
  exact (continuous_applyAt v).comp Test.continuous_eval
end SharpPeriods.Schemes
