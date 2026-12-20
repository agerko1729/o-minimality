module

public import PeriodLogarithmicFlags.Coordinates

@[expose] public section

/-!
# The double grades in a simultaneous basis are free
-/

noncomputable section

namespace SharpPeriods.LogarithmicFlags

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}
open LogarithmicRows
open MarkedLattice (band)
open CurveTest.DiscGerm (K O)
open scoped CurveTest CurveTest.DiscGerm
variable {r : ℕ}



open BoundaryFlag (act)
open BoundaryLattice (Sq right)

theorem free {l : ℕ} (f : ℤ → Set (Fin r)) (w : Fin (l+1) → Set (Fin r))
    (h : Monotone (band K ∘ w)) : BoundaryFlag.C1 O (band K ∘ f) (band K ∘ w) := by
  refine BoundaryFlag.regular_split (BoundaryFlag.inc O K r) _ _ h ?_ ?_
  · intro x y e
    exact funext fun i => IsFractionRing.injective O K (congrFun e i)
  intro i
  exact ⟨MarkedLattice.restrict O (w i),MarkedLattice.restrict K (w i),
    fun x => (MarkedLattice.mask _ x).symm,MarkedLattice.projects K (w i) f⟩

theorem undo (X : Sq K r) (h : IsUnit X) (L : BoundarySpaces.Sub K r) :
    act (right X⁻¹ (Matrix.isUnit_nonsing_inv_iff.mpr h)) (L.map X.vecMulLinear)=L := by
  change (L.map X.vecMulLinear).map X⁻¹.vecMulLinear=L
  have he : X⁻¹.vecMulLinear.comp X.vecMulLinear=LinearMap.id := by
    apply LinearMap.ext
    intro v
    change Matrix.vecMul (Matrix.vecMul v X) X⁻¹=v
    rw [Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h),Matrix.vecMul_one]
  rw [← Submodule.map_comp,he,Submodule.map_id]


end SharpPeriods.LogarithmicFlags
