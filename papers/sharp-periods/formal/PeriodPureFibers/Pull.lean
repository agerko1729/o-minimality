module

public import PeriodPureCech

@[expose] public section

/-! # Filtered pullback along a regular map of affine scheme pairs -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureFibers
open AlgebraicBundleCech PureForms PureCech Schemes CoverIndependence LocalPeriods

open Embeddings
variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {u : K →ₐ[ℂ] L} {A : AlgebraicPairs.Covering m K} {B : AlgebraicPairs.Covering m L}
  (a : RelativeBase.Arrow u A B) {k : ℕ}

theorem pull_step (j : ℤ) (x : A.cochains.Cohomology k) (h : x ∈ PureSubcover.flag A k j) :
    a.induced k x ∈ PureSubcover.flag B k j := by
  obtain ⟨v,hv,rfl⟩ := h
  rw [a.induced_class]
  refine ⟨_,?_,rfl⟩
  change Leray.Above A _ v.val at hv
  intro n hn
  funext i
  change a.cell n i (v.val n i) = 0
  rw [hv n hn,Pi.zero_apply,map_zero]

variable {X Y Z W : Space} {p : X ⟶ affine K} {f : Y ⟶ X} {C : Cover X m}
  {q : Z ⟶ affine L} {g : W ⟶ Z} {D : Cover Z m}
  (h : CoverMap p f C q g D u) (T : Regions C f) (U : Regions D g)

theorem regular (j : ℤ) (v : T.Cohomology p k) (hv : v ∈ intrinsic T p k j) :
    h.change T U v ∈ intrinsic U q k j := by
  let a := h.algebraic T U
  have e := a.square_induced (generators _) (generators _) k v
  change U.restricted q (h.change T U v) = a.induced k (T.restricted p v) at e
  change U.restricted q _ ∈ PureSubcover.flag _ k j
  rw [e]
  exact pull_step a j _ hv

end SharpPeriods.PureFibers
