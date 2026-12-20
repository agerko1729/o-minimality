module

public import PeriodPureOne.Curves

@[expose] public section

/-! # Opposition for projective hyperelliptic curves and the principal genus-one polarization. -/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureOne
open AlgebraicBundleCech Schemes Cycles.Transport Deligne
open PureDegeneration PureFibers PureHyperHodge PureTwoRows PureCech
attribute [local instance] PureAtlas.smooth PureFibers.smooth PureFibers.compact joint_smooth
variable {X Y : Space} (p : X ⟶ affine ℂ) (b : Y ⟶ X)
  [IsClosedImmersion b.left] [AlgebraicGeometry.Smooth p.left] [AlgebraicGeometry.Smooth (b ≫ p).left]
  [IsSeparated p.left] [CompactSpace X.left]

open PureHyperelliptic (Data)
variable {g : ℕ} (H : Data g)

theorem scheme : Pure (PureHyperScheme.morphism H) (PureHyperScheme.mark H) g :=
  curve _ _ (PureHyperScheme.result H).numbers (PureHyperScheme.result H).strict

theorem elliptic_scheme (K : Data 1) :
    principal (PureHyperScheme.morphism K) (PureHyperScheme.mark K) ∧ SchemeHodge K :=
  genus_one _ _ (PureHyperScheme.result K).numbers (PureHyperScheme.result K).strict

theorem isomorphic [IsEmpty Y.left] (e : PureHyperScheme.scheme H ≅ X) : Pure p b g := by
  have := PureCompact.subspace e.inv
  obtain ⟨a,c⟩ := PureHyperScheme.transfer H p b e
  exact curve p b c a

variable {B : Space} [Smooth B.hom] (P : GeometricPeriods.Pair B) (x : Point B)
  [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) x).left]

theorem fiber (e : PureHyperScheme.scheme H ≅ pull P.p x) :
    PureFibers.Strict P.p P.i x ∧
    (∀j,IsCompl (geometric P x j) ((geometric P x ((P.degree:ℤ)+1-j)).comap (MixedStrictness.starV P x))) := by
  have h := isomorphic (pr₂ P.p x) (pullMap P.p x P.i) H e
  exact ⟨h.strict,PureTransfer.real P x (h.opposed _)⟩

theorem elliptic_fiber (K : Data 1) (e : PureHyperScheme.scheme K ≅ pull P.p x) :
    PureFibers.Conclusion P x := by
  have := PureCompact.subspace e.inv
  obtain ⟨s,c⟩ := PureHyperScheme.transfer K (pr₂ P.p x) (pullMap P.p x P.i) e
  exact PureTransfer.pure P x s ((genus_one _ _ c s).2.purity _).1

structure Claims : Prop where
  criterion : ∀ {X Y : Space} (p : X ⟶ affine ℂ) (b : Y ⟶ X)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left] [CompactSpace (Point X)],
    2*Module.finrank ℂ (canonical p b 1 1) ≤ Module.finrank ℂ (Dual (b:=b) p 1 idPoint) ∧
    (opposed p b 1 ↔ halfRank p b)
  hyperelliptic : ∀ {g : ℕ} (H : Data g),Pure (PureHyperScheme.morphism H) (PureHyperScheme.mark H) g
  elliptic : ∀ (K : Data 1), principal (PureHyperScheme.morphism K) (PureHyperScheme.mark K) ∧ SchemeHodge K
  fiber : ∀ {g:ℕ} (H : Data g) {B : Space} [Smooth B.hom] (P : GeometricPeriods.Pair B) (x : Point B)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) x).left],
    (PureHyperScheme.scheme H ≅ pull P.p x) → Strict P.p P.i x ∧
    (∀j,IsCompl (geometric P x j) ((geometric P x ((P.degree:ℤ)+1-j)).comap (MixedStrictness.starV P x)))

theorem verified : Claims where
  criterion p b _ _ _ _ _ _ := ⟨dimension p b,criterion p b⟩
  hyperelliptic := scheme
  elliptic := elliptic_scheme
  fiber := fiber

end SharpPeriods.PureOne
