module

public import PeriodProjectiveMotion.Single

@[expose] public section

/-!
# All degrees of a product with a smooth projective curve and moving marks
-/

noncomputable section

namespace SharpPeriods.ProjectiveMotion

open Set Function Filter CategoryTheory AlgebraicGeometry
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open DeligneTerms (Pure)
open DeligneCech (points)
open PureAtlas (structureMap)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {S X A Z : Space} {n : ℕ}


open DeligneMarked (mixed)
open DeligneStrata (Structure Variation)
variable [Smooth S.hom] [LocallyOfFiniteType A.hom] [CompactSpace A.left]
  (p : A ⟶ S) (i : Z ⟶ A) [IsClosedImmersion i.left]
  (D : GraphProduct.Product (Y:=Point X) (along p) (range (along i)) n)
  [T2Space (Point X)]

def admissible [Pure X] (k : ℕ) :=
  if k=1 then DeligneSystems.Admissible (M p i D k) 0 2 else DeligneSystems.Admissible (M p i D k) k 1
structure Result [Pure X] : Prop where
  intrinsic : ∀ k,Intrinsic p i D k (M p i D k) ∧ ∃! N,Intrinsic p i D k N
  motion : CompactHodge.Result (P:=pair p i D 1) (labels p i D) (first p i D)
  variation : ∀ k,Variation (M p i D k) ∧ admissible p i D k

variable (b : Fin n → (S ⟶ X)) (t : ∀ j x,D.m j x=along (b j) x)
include t
theorem profile [Pure X] [UniversallyClosed X.hom] [CompactSpace (Point X)] (a : DeligneProfiles.Profile X) :
    Result p i D := by
  have m := CompactHodge.result (P:=pair p i D 1) (labels p i D) (first p i D) b t
  refine ⟨fun k => ⟨intrinsic p i D k,unique p i D k⟩,m,fun k => ?_⟩
  by_cases h : k=1
  · subst k
    rw [admissible,ite_eq_left rfl,one]
    exact ⟨m.comparison,m.boundary (DelignePureAbsolute.ordinary X a.polar 1)⟩
  rw [admissible,ite_eq_right h]
  exact single p i D a k h

theorem standard [PureIntrinsic.Projective X] [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom] :
    ∃ a : Pure X,@Result _ _ _ _ _ _ _ _ p i _ D _ a := by
  have : IsProper X.hom := PureIntrinsic.proper X
  have := PureIntrinsic.points X
  have h := DeligneProjectiveCurves.curve X
  have := h.pure
  exact ⟨h.pure,profile p i D b t h⟩

end SharpPeriods.ProjectiveMotion
