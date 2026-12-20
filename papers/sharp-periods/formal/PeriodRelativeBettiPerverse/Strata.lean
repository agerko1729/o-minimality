module

public import PeriodRelativeBettiPerverse.Higher
public import PeriodRelativeBettiPerverse.Dimension
public import PeriodRelativeBettiDegrees.Theorem

@[expose] public section

/-!
# One pure-dimensional partition, hypercover and cohomological range for every degree
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Perverse

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes Set
open scoped Schemes Geometric
attribute [local instance] HasDerivedCategory.standard

variable {S X Y : Space} (p : X ⟶ S) (i : Y ⟶ X) [LocallyOfFiniteType S.hom]

def Identifies (n d : ℕ) := LocalSystem.Conclusion p i ∧
  ∃ (a : Range (imageQ p i) n) (b : Range (imageC p i) n),
    (∀ k : ℕ, Nonempty (a.image d ((k:ℤ)+d) ≅ (place ℚ (Image.space S) d).obj (LocalSystem.localSystem (family p i) k)) ∧
      Nonempty (b.image d ((k:ℤ)+d) ≅ (place ℂ (Image.space S) d).obj ((family p i).rule k).sheaf) ∧
      Nonempty ((derivedExtension (Image.space S)).obj (a.image d ((k:ℤ)+d)) ≅ b.image d ((k:ℤ)+d))) ∧
    (∀ j : ℤ, j < d ∨ (n : ℤ) + d ≤ j → IsZero (a.image d j) ∧ IsZero (b.image d j))

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]
  {n : ℕ} (h : BoundedBy p i n)

include h in
theorem identifies (hb : Local.Invariant (family p i)) (d : ℕ) : Identifies p i n d :=
  ⟨LocalSystem.conclusion p i hb,rangeQ p i hb.stable h,rangeC p i hb.stable h,
    fun k => ⟨⟨rational d p i hb.stable h k⟩,⟨complex d p i hb.stable h k⟩,⟨extension d p i hb.stable h k⟩⟩,
    fun _ hj => ⟨Range.vanish _ _ _ hj,Range.vanish _ _ _ hj⟩⟩

include h in
theorem change {T : Space} [LocallyOfFiniteType T.hom] [CompactSpace T.left] (u : T ⟶ S)
    {U : Set S.left} (hU : Geometric.Supports p i U) (hu : range u.left ⊆ U) (d : ℕ) :
    Identifies (pr₂ p u) (pullMap p u i) n d := by
  refine identifies _ _ (fun y k hk => ?_) (Local.invariant _ _ (Geometric.Supports.restricted p i u hU hu)) d
  let _ := h (along u y) k hk
  exact (rebase p i k u y).injective.subsingleton

variable [CompactSpace S.left]

def Conclusion := ∃ (n : ℕ) (C : Hypercover.Pair i (n+2) (n+2)) (P : Geometric.Partition S univ),
    BoundedBy p i n ∧ ∀ T ∈ P.pieces, ∃ d, SmoothOfRelativeDimension d T.space.hom ∧
      Hyperdescent.Pair.Supports C p T.support ∧ Hyperdescent.Pair.Travel.Works p i C T.support ∧
      Identifies (pr₂ p T.enter) (pullMap p T.enter i) n d ∧
      ∀ (V : Space) [LocallyOfFiniteType V.hom] [CompactSpace V.left] (u : V ⟶ S),
        range u.left ⊆ T.support → ∀ m, Identifies (pr₂ p u) (pullMap p u i) n m

/-- The direct images here are taken after restriction of the
scheme pair to each stratum. The same range, diagram and
partition apply to every degree. -/
theorem strata : Conclusion p i := by
  obtain ⟨m,hm⟩ := Degrees.bound p i
  obtain ⟨C⟩ := Hypercover.closed i (m+2)
  obtain ⟨D,hD⟩ := partition ⊤ (Hyperdescent.Pair.selectable C p)
  refine ⟨m,C,D,hm,fun T hT => ?_⟩
  obtain ⟨⟨d,hd⟩,h⟩ := hD T hT
  exact ⟨d,hd,h,Hyperdescent.Pair.Travel.works p i C h,change p i hm T.enter h.base Subset.rfl d,
    fun _ _ _ u hu m => change p i hm u h.base hu m⟩

end SharpPeriods.RelativeBetti.Perverse
