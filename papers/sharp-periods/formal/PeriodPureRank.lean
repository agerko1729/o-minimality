module

public import PeriodPureRank.Rows
public import PeriodPureFibers

@[expose] public section

/-! # Strictness and equality in the Hodge number bounds -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureRank
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration PureGraded

open PureForms
attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar
attribute [local instance] rowGroup rowModule kernelAdd kernelModule

open AlgebraicBundleCech CategoryTheory AlgebraicGeometry Schemes PureCech

variable {X Y : Space} {m : ℕ} {U : Cover X m} {b : Y ⟶ X} (T : Regions U b) (p : X ⟶ affine ℂ)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left] [IsSeparated p.left] [CompactSpace X.left]

abbrev Betti (k : ℕ) := Module.finrank ℂ (Dual (b:=b) p k idPoint)

theorem scheme (h : ∀ k n, FiniteDimensional ℂ (Horizontal (diagram T p) k n)) :
    (∀ k, Betti (b:=b) p k ≤ hodgeSum (diagram T p) k) ∧
    (PureFibers.strict p b ↔ ∀ k, Betti (b:=b) p k = hodgeSum (diagram T p) k) := by
  have e (k) : Module.finrank ℂ ((diagram T p).H k) = Betti (b:=b) p k :=
    (integration T p (PureFibers.layout p b T) k).finrank_eq
  have a (k) : Betti (b:=b) p k ≤ hodgeSum (diagram T p) k := (e k).symm.trans_le (estimate _ _ (h k))
  rw [PureFibers.strict_on p b T,strict _ h]
  exact ⟨a,fun w k=>(a k).antisymm ((w k).trans_eq (e k)),fun w k=>(w k).symm.le.trans_eq (e k).symm⟩

structure Claims : Prop where
  subquotient : ∀ {C : System} {P : Grade C} (F : Filtration P) (k : ℕ) (j : ℤ),
    ∃ g : surviving F k j →ₗ[ℂ] Piece F k j, Surjective g ∧ g.comp (edge F k j).rangeRestrict = leading F k j
  criterion : ∀ {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G),
    (∀ k n,FiniteDimensional ℂ (Horizontal S k n)) →
      ((filtration S).Strict ↔ ∀k,hodgeSum S k≤Module.finrank ℂ (S.H k))
  scheme : ∀ {X Y : Space} {m : ℕ} {U : Cover X m} {b : Y ⟶ X} (T : Regions U b) (p : X ⟶ affine ℂ)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left] [IsSeparated p.left] [CompactSpace X.left],
    (∀ k n, FiniteDimensional ℂ (Horizontal (diagram T p) k n)) →
    (∀ k, Betti (b:=b) p k ≤ hodgeSum (diagram T p) k) ∧
    (PureFibers.strict p b ↔ ∀ k, Betti (b:=b) p k = hodgeSum (diagram T p) k)

theorem verified : Claims := ⟨@quotient,@strict,@scheme⟩

end SharpPeriods.PureRank
