module

public import PeriodRestriction.Restriction
public import PeriodPureCech.Period

@[expose] public section

/-! # Independence of the period filtration from all coordinates and charts -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureCech
open AlgebraicBundleCech PureForms Schemes CoverIndependence
variable {X Y : Space} {l m : ℕ} {C : Cover X l} {D : Cover X m} {b : Y ⟶ X}
  (T : Regions C b) (V : Regions D b) {K : Type} [CommRing K] [Algebra ℂ K]
  (p : X ⟶ affine K)

open LocalPeriods.Reindex
variable [Algebra.FiniteType ℂ K] [Nontrivial K]
  (E E' : AffineRings.Layout (T.covering p).cochains) (J : AffineRings.Layout (V.covering p).cochains)

theorem period_layout {k} (z : T.Cohomology p k) (x : Point (affine K)) :
    T.period p E z x = T.period p E' z x := by
  let a := LocalPeriods.Reindex.identity p b C
  apply LinearMap.ext
  intro v
  have e := (a.periods T T E E z x v).symm.trans (a.periods T T E E' z x v)
  rw [show a.change T T z = z from action_id T z] at e
  exact e

variable (k : ℕ) (s : AlgebraicBundleSheet.Pt K) [Mono b.left] [Smooth p.left] [Smooth (b ≫ p).left]

theorem layout_eq : pairing T p E k s = pairing T p E' k s := by
  apply LinearMap.ext; intro v
  obtain ⟨z,rfl⟩ := (all_classes T p k).2 v
  rw [actual,actual,period_layout T p E E']

theorem layout_independent : betti T p E k s = betti T p E' k s := by
  funext j
  rw [betti,betti,layout_eq T p E E']

theorem invariant (Z : Regions (both C D) b) : betti T p E k s = betti V p J k s := by
  let U := AffineRings.affine K
  let P := Embeddings.frames (T.covering p)
  let Q := Embeddings.frames (V.covering p)
  rw [layout_independent T p E (Embeddings.layout _ U P),
    layout_independent V p J (Embeddings.layout _ U Q)]
  exact betti_eq T V p k s U P Q Z

end SharpPeriods.PureCech
