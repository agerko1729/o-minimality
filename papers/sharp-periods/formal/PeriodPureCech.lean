module

public import PeriodPureCech.Invariance
public import PeriodPureCech.Integration

@[expose] public section

/-! # Intrinsic form-degree filtration and periods on affine covers of smooth pairs -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureCech
open AlgebraicBundleCech PureForms Schemes CoverIndependence

structure Claims : Prop where
  steps : ∀ {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ} (A : AlgebraicPairs.Covering m K)
    [∀i, Algebra ℂ (A.ring i)] [∀i, IsScalarTower ℂ K (A.ring i)] (ha : Plain A),
    ((filtration (rings A)).Strict ↔ PureSubcover.Strict A) ∧ ∀ k j x,
      relative A ha x ∈ F (rings A) k j ↔ x ∈ PureSubcover.flag A k j
  comparison : ∀ {X Y : Space} {l m : ℕ} {C : Cover X l} {D : Cover X m} {b : Y ⟶ X}
    (T : Regions C b) (V : Regions D b) {K : Type} [CommRing K] [Algebra ℂ K]
    (p : X ⟶ affine K) [LocallyOfFiniteType X.hom] [IsAffineHom (pullback.diagonal X.hom)]
    [IsClosedImmersion b.left],
    ((filtration (diagram T p)).Strict ↔ (filtration (diagram V p)).Strict) ∧
      ∀ k j z, compare T V p k z ∈ intrinsic V p k j ↔ z ∈ intrinsic T p k j
  periods : ∀ {X Y : Space} {l m : ℕ} {C : Cover X l} {D : Cover X m} {b : Y ⟶ X}
    (T : Regions C b) (V : Regions D b) (_Z : Regions (both C D) b) {K : Type}
    [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K) [Algebra.FiniteType ℂ K] [Nontrivial K]
    [Mono b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    (E : AffineRings.Layout (T.covering p).cochains) (J : AffineRings.Layout (V.covering p).cochains) k s,
    betti T p E k s = betti V p J k s ∧
      ∀ j v, v ∈ betti T p E k s j ↔ ∃ z ∈ intrinsic T p k j, T.period p E z (specMap s) = v
  perfect : ∀ {X Y : Space} {l : ℕ} {C : Cover X l} {b : Y ⟶ X} (T : Regions C b) (p : X ⟶ affine ℂ)
    [Mono b.left] [Smooth p.left] [Smooth (b ≫ p).left] (E : AffineRings.Layout (T.covering p).cochains) k,
    Bijective (pairing T p E k idPoint) ∧ ∀ j v,
      integration T p E k v ∈ betti T p E k idPoint j ↔ v ∈ F (diagram T p) k j

theorem verified : Claims where
  steps A _ _ ha := ⟨strictness A ha,fun _ j x => step A ha j x⟩
  comparison T V _ _ _ p _ _ _ := ⟨strict_iff T V p ((both _ _).regions _),fun _ j z => cover_independent T V p j z⟩
  periods T V Z _ _ _ p _ _ _ _ _ E J k s := ⟨invariant T V p E J k s Z,membership T p E k s⟩
  perfect T p _ _ _ E k := ⟨(integration T p E k).bijective,detects T p E k⟩

end SharpPeriods.PureCech
