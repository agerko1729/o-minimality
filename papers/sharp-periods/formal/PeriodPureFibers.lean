module

public import PeriodPureFibers.Pull
public import PeriodPureFibers.Geometric

@[expose] public section

/-! # Canonical de Rham steps on geometric fibers of smooth pairs -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureFibers
open AlgebraicBundleCech PureForms PureCech Schemes CoverIndependence LocalPeriods

open PureDegeneration
attribute [local instance] smooth compact joint_smooth joint_mono

structure Results {S X Y : Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (b : Y ⟶ X) (x : Point S)
    [IsClosedImmersion b.left] [Smooth (pr₂ p x).left] [Smooth (pr₂ (b ≫ p) x).left]
    [IsSeparated (pr₂ p x).left] [CompactSpace (pull p x).left] : Prop where
  bounded : ∀ k, Antitone (flag p b x k) ∧
    (∀ j ≤ 0,flag p b x k j = ⊤) ∧ ∀ j : ℤ,(k:ℤ) < j → flag p b x k j = ⊥
  integration : ∀ {m} {C : Cover (pull p x) m} (T : Regions C (pullMap p x b))
    (E : AffineRings.Layout (T.covering (pr₂ p x)).cochains),
    (Strict p b x ↔ (filtration (diagram T (pr₂ p x))).Strict) ∧
      ∀ k, flag p b x k = fun j => (F (diagram T (pr₂ p x)) k j).map (integrate p b x T E k).toLinearMap
  zero : Polarizable p b x 0
  diagonal : ∀ {m} {C : Cover (pull p x) m} (T : Regions C (pullMap p x b)),
    (∀ k n : ℕ,2*n ≠ k → RowExact (diagram T (pr₂ p x)) k n) → Strict p b x ∧ ∀ k,Polarizable p b x k

structure Claims : Prop where
  regular : ∀ {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] {u : K →ₐ[ℂ] L}
    {X Y Z W : Space} {p : X ⟶ affine K} {b : Y ⟶ X} {C : Cover X m}
    {q : Z ⟶ affine L} {g : W ⟶ Z} {D : Cover Z m}
    (h : CoverMap p b C q g D u) (T : Regions C b) (U : Regions D g) k j (v : T.Cohomology p k),
    v ∈ intrinsic T p k j → h.change T U v ∈ intrinsic U q k j
  smooth : ∀ {S X Y : Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (b : Y ⟶ X) (x : Point S)
    [IsClosedImmersion b.left] [Smooth (pr₂ p x).left] [Smooth (pr₂ (b ≫ p) x).left]
    [IsSeparated (pr₂ p x).left] [CompactSpace (pull p x).left], Results p b x
  geometric : ∀ {S : Space} [Smooth S.hom] (P : GeometricPeriods.Pair S) (x : Point S)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left]
    {m} {C : Cover (pull P.p x) m} (T : Regions C (pullMap P.p x P.i)),
    (∀ k n : ℕ,2*n ≠ k → RowExact (diagram T (pr₂ P.p x)) k n) → Conclusion P x

theorem verified : Claims where
  regular h T U _ j v := regular h T U j v
  smooth p b x _ _ _ _ _ := {
    bounded := limits p b x
    integration := fun T E => ⟨strict_on _ _ T,computed p b x T E⟩
    zero := degree_zero p b x
    diagonal := fun T => rows p b x T }
  geometric P x _ _ _ _ _ T := of_rows P x T

end SharpPeriods.PureFibers
