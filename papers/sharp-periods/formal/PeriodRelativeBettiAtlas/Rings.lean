module

public import PeriodRelativeBettiAtlas.Layout

@[expose] public section

/-!
# Cancellation in the base-algebra diagram
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Schemes Hypercover Cycles.Chains
open scoped Schemes AffineRings Classical

namespace Layout

variable {K : Type} [CommRing K] [Algebra ℂ K] {N : ℕ} {X Y : Space} {i : Y ⟶ X}
  {C : Hypercover.Pair i N N} {p : X ⟶ affine K} (A : Layout C p) (j l : (shape N).Node)

def test (g : (ladder C.map).term l ⟶ (ladder C.map).term j) : Free (A.R j →ₐ[K] A.R l) :=
  if h : Preserves (p := p) g then atom (A.relative g h) else 0

theorem joint (t : (shape N).Node) (e : (shape N).Edge j t) (f : (shape N).Edge t l) :
    A.test j l ((ladder C.map).arrow t l f ≫ (ladder C.map).arrow j t e) =
      atom ((A.edge t l f).comp (A.edge j t e)) := by
  have h : Preserves (p := p) ((ladder C.map).arrow t l f ≫ (ladder C.map).arrow j t e) := by
    unfold Preserves
    rw [Category.assoc,Base.arrow_parameter,Base.arrow_parameter]
  rw [test,dite_eq_left h]
  apply congrArg atom
  exact AlgHom.ext fun x => DFunLike.congr_fun
    (A.pull_comp ((ladder C.map).arrow j t e) ((ladder C.map).arrow t l f)).symm x

/-- The absolute rings are smooth. Each arrow is an algebra
homomorphism over the specified base. -/
abbrev rings : AlgebraicBundleDiagram.Rings K (shape N) where
  R := A.R
  map := A.edge
  cancel j l := by
    have h := (ladder C.map).cancellation j l (A.test j l)
    simpa only [A.joint] using h

instance : Algebra.Smooth ℂ (A.rings.R j) := A.smooth j

end Layout

end SharpPeriods.Hyperdescent.Pair
