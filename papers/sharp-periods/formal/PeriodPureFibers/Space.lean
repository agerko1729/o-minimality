module

public import PeriodPureCech

@[expose] public section

/-! # The canonical filtration on integrated classes of an individual smooth pair -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureFibers
open AlgebraicBundleCech PureForms PureCech Schemes CoverIndependence
variable {X Y : Space} (p : X ⟶ affine ℂ) (b : Y ⟶ X)
variable [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
  [IsSeparated p.left] [CompactSpace X.left]

/-- One finite affine cover of a quasi-compact, smooth, separated pair. -/
def cover : Cover X (exists_cover X).choose := Classical.choice (exists_cover X).choose_spec

def regions : Regions (cover (X:=X)) b := by
  have := locallyFinite p
  have := separated p
  exact (cover (X:=X)).regions b

abbrev layout {m} {C : Cover X m} (T : Regions C b) :=
  Embeddings.layout _ (AffineRings.affine ℂ) (Embeddings.frames (T.covering p))

def canonical (k : ℕ) : ℤ → Submodule ℂ (Dual (b:=b) p k idPoint) :=
  PureCech.betti (regions p b) p (layout p b (regions p b)) k idPoint

def strict := (filtration (diagram (regions p b) p)).Strict

variable {m} {C : Cover X m} (T : Regions C b) (E : AffineRings.Layout (T.covering p).cochains)

def joint : Regions (both (cover (X:=X)) C) b := by
  have := locallyFinite p
  have := separated p
  exact (both _ _).regions b

theorem computes (k : ℕ) : canonical p b k = PureCech.betti T p E k idPoint :=
  invariant _ _ p _ _ k idPoint (joint p b)

omit [Smooth (b ≫ p).left] in
theorem strict_on : strict p b ↔ (filtration (diagram T p)).Strict :=
  strict_iff _ T p (joint p b)

theorem membership {k} (j : ℤ) (v : T.Cohomology p k) :
    T.period p E v (specMap idPoint) ∈ canonical p b k j ↔ v ∈ intrinsic T p k j := by
  rw [computes p b T E,←PureCech.actual]
  exact (PureCech.detects T p E k j (underlying T p v)).trans (reads T p v)

theorem bounded (k : ℕ) : Antitone (canonical p b k) ∧
    (∀ j ≤ 0, canonical p b k j = ⊤) ∧ ∀ j : ℤ,(k:ℤ) < j → canonical p b k j = ⊥ :=
  ⟨antitone ..,fun _ h => PureCech.full _ _ _ _ h,fun _ h => PureCech.vanishes _ _ _ _ _ h⟩

end SharpPeriods.PureFibers
