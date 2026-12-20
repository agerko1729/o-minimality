module

public import PeriodPureDiamond.Dimension

@[expose] public section

/-! # A criterion for the integral Hodge structures of schemes using coherent cohomology -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureDiamond
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration PureGraded

open PureForms
attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar
attribute [local instance] rowGroup rowModule kernelAdd kernelModule

open PureRank

open AlgebraicBundleCech CategoryTheory AlgebraicGeometry Schemes PureCech
variable {X Y : Space} {m : ℕ} {U : Cover X m} {b : Y ⟶ X} (T : Regions U b) (p : X ⟶ affine ℂ)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left] [CompactSpace (Point X)]

omit [IsSeparated p.left] [CompactSpace X.left] in
theorem detect : Detect (diagram T p) := by
  let S:=diagram T p
  let E:=DeligneCech.frames T p (PureFibers.layout p b T)
  have : CompactSpace (DeligneCech.points X):=inferInstanceAs (CompactSpace (Point X))
  have h:Detect S.abs:=fun z a c d=>PureReality.detect S E (DeligneCech.atlas T p rfl)
    (fun i _=>complex_smooth T p i) z a c 0 d (by rw [(S.graded E 1).map_zero,(PureReality.real S).bar.map_zero])
  rwa [absolute_eq] at h

omit [CompactSpace (Point X)] in
theorem compare : Module.finrank ℂ (F (diagram T p) 1 1) = Module.finrank ℂ (PureFibers.canonical p b 1 1) := by
  let E:=PureFibers.layout p b T
  rw [PureFibers.computes p b T E]
  exact ((integration T p E 1).finrank_map_eq _).symm

theorem double : Double (diagram T p) := by
  rw [Double,compare T p,(integration T p (PureFibers.layout p b T) 1).finrank_eq]
  exact PureOne.dimension p b

theorem degeneration (h:Off (diagram T p))
    (v:∀n,FiniteDimensional ℂ (Horizontal (diagram T p) 1 n))
    (a:horizontal (diagram T p) 1 0 ≤ horizontal (diagram T p) 1 1) :
    PureFibers.strict p b ∧ PureOne.halfRank p b := by
  obtain ⟨s,c⟩:=strict _ h (detect T p) (double T p) v a
  rw [compare T p,(integration T p (PureFibers.layout p b T) 1).finrank_eq] at c
  exact ⟨(PureFibers.strict_on p b T).mpr s,c⟩

theorem curve {g:ℕ} (t:PureTwoRows.Table (diagram T p) g) :
    PureFibers.strict p b ∧ PureTwoRows.Numbers p b g := by
  have h:Off (diagram T p):=fun k n a d=>t.zero k n (by omega)
  have v:horizontal (diagram T p) 1 0 ≤ horizontal (diagram T p) 1 1:=t.h01.le.trans t.h10.ge
  obtain ⟨s,_⟩:=degeneration T p h (t.finite 1) v
  exact ⟨s,PureTwoRows.numbers p b T (PureFibers.layout p b T) (t.counts ((PureFibers.strict_on p b T).mp s))⟩

theorem polarized [SmoothOfRelativeDimension 1 X.hom] (e:range (along b)=∅) {g:ℕ}
    (t:PureTwoRows.Table (diagram T p) g) : PurePolar.Realized p e ∧ PureHyperHodge.Curve p b g := by
  obtain ⟨s,c⟩:=curve T p t
  exact PurePolar.curves p e c s

end SharpPeriods.PureDiamond
