module

public import PeriodRelativeBettiLocal.Stratify

@[expose] public section

/-!
# Closed statements on derived Betti images on all algebraic strata
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Local

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry
open scoped Schemes Geometric AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

structure Claims : Prop where
  strata : ∀ (S : Schemes.Space) [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    (n : ℕ) (X Y : Fin n → Schemes.Space) (p : ∀ i, X i ⟶ S) (f : ∀ i, Y i ⟶ X i)
    [∀ i, LocallyOfFiniteType (X i).hom] [∀ i, CompactSpace (X i).left]
    [∀ i, IsClosedImmersion (f i).left],
      ∃ D : Geometric.Partition S univ, ∀ T ∈ D.pieces,
        ∀ (Z : Schemes.Space) [LocallyOfFiniteType Z.hom] [CompactSpace Z.left] (u : Z ⟶ S),
          range u.left ⊆ T.support → ∀ i, Conclusion (Schemes.pr₂ (p i) u) (Schemes.pullMap (p i) u (f i))
  realizes : ∀ (S X Y : Schemes.Space) [Smooth S.hom]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p : X ⟶ S) (f : Y ⟶ X) [IsClosedImmersion f.left]
    (k : ℕ) (h : Stable (family p f)) (M : S.left.Modules) [SheafOfModules.IsLocallyFree M]
    [SheafOfModules.IsFiniteType M] (D : AlgebraicBundle.Connection M) (d : ℤ)
    (e : AnalyticDR.Realizes D (Image.cohomology p f k) d),
      (∀ (O : S.left.Opens) (a : Γ(M,O)) (x : Schemes.Point S) (z : Schemes.betti p f x k),
        (dual p f k h D e x z).eval a = (fromImage p f k h D e).sectionClass a x z) ∧
      (∀ (x y : Schemes.Point S) (γ : Path x y) (w : ∀ i, Schemes.betti p f (γ i) k),
        AlgebraicBundle.Along D γ (fun i => dual p f k h D e (γ i) (w i)) ↔
          ∀ i j, Variation.Paths.includeClass p f k γ i rfl (w i) =
            Variation.Paths.includeClass p f k γ j rfl (w j))

theorem verified : Claims where
  strata _ _ _ _ X Y p f _ _ _ := by
    obtain ⟨D,hD⟩ := simultaneous Finset.univ X Y p f
    exact ⟨D,fun T hT _ _ _ u hu i => hD T hT _ u hu i (Finset.mem_univ _)⟩
  realizes _ _ _ _ _ _ p f _ k h _ _ _ D _ e :=
    ⟨fun _ a x z => evaluation p f k h D e a x z,fun _ _ γ w => transport p f k h D e γ w⟩

end SharpPeriods.RelativeBetti.Local
