module

public import PeriodRelativeBettiExact.Exact
public import PeriodMixedStalks.Mixed

@[expose] public section

/-!
# Bifiltered exactness when the singular maps preserve the supplied flags
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComparison HodgeBundles Set
open scoped Schemes AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

namespace Triple.System

variable {S : Schemes.Space} [Smooth S.hom] {A : Triple S} {h : A.Stable} {d : ℤ} (D : A.System h d) (j : Degree)

abbrev rationalArrow (A : Triple S) (h : A.Stable) (j : Degree) :
    Coefficients.higher (A.object h j) ⟶ Coefficients.higher (A.object h j.next) :=
  (A.operation j).mapQ (h j.tag) (h j.next.tag)

include D in
theorem response (x : Schemes.Point S) : PerverseMorphisms.response (rationalArrow A h j) x = (A.fiber x).linear j :=
  (PerverseMorphisms.responds (D j) (D j.next) (D.step j) (rationalArrow A h j) x (D.compares j)).symm.trans
    (D.onBetti j x)

variable {l : ℕ} {w : ℕ → ℤ} (F : PerverseMorphisms.Flags (D j) l w) (G : PerverseMorphisms.Flags (D j.next) l w)

abbrev bettiArrow (A : Triple S) (h : A.Stable) (j : Degree) (x : Schemes.Point S) :
    PerverseMorphisms.V (A.object h j) x →ₗ[ℂ] PerverseMorphisms.V (A.object h j.next) x :=
  (A.fiber x).linear j

def Compatible := (∀ x i, MapsTo (bettiArrow A h j x) (F.system.weight x i) (G.system.weight x i)) ∧
  ∀ x p, MapsTo (bettiArrow A h j x) (F.system.hodge x p) (G.system.hodge x p)

theorem compatible_iff : D.Compatible j F G ↔ PerverseMorphisms.Preserves (rationalArrow A h j) F G := by
  unfold Compatible PerverseMorphisms.Preserves
  simp only [D.response,bettiArrow]

theorem mixed (e : D.Compatible j F G) :
    PerverseMorphisms.Mixed (D.step j) (rationalArrow A h j) F G ∧ MixedStalks.Filtered (D.step j) F G := by
  have h' := PerverseMorphisms.mixed (D.step j) (rationalArrow A h j) F G (D.compares j)
    ((D.compatible_iff j F G).mp e)
  exact ⟨h',MixedStalks.mixed h'⟩

theorem bifiltered (e : D.Compatible j F G) (p : ℤ) (i : Fin (l+1)) :
    (∀ s, MixedStalks.partImage (D.map j) (F.steps.G p) (F.steps.W i) s =
      MixedStalks.step s (G.steps.G p) ⊓ MixedStalks.step s (G.steps.W i) ⊓ (Map.stalk (D.map j.next) s).ker) ∧
    ∀ U : S.left.Opens, IsAffineOpen U →
      (MixedStalks.piece (F.steps.G p) U ⊓ MixedStalks.piece (F.steps.W i) U).map (Map.app (D.map j) U) =
      MixedStalks.piece (G.steps.G p) U ⊓ MixedStalks.piece (G.steps.W i) U ⊓ (Map.app (D.map j.next) U).ker :=
  MixedStalks.Result.exact _ _ _ _ _ _ ((D.mixed j F G e).2.joint p i) (D.zero j) (D.exact_fiber j)

end Triple.System

end SharpPeriods.RelativeBetti.LongExact
