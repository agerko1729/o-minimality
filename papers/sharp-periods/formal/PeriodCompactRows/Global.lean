module

public import PeriodCompactRows.Arc

@[expose] public section

/-!
# Algebraicity without choosing or stratifying the comparison
-/

noncomputable section

namespace SharpPeriods.CompactRows

open Set Function Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods PureCup RegularSections
open Schemes (Space Point along)
open DeligneCech (points)
open Hodge (Vec)
open MixedComparison (V)
open AlgebraicBundle (Op)
open ProperPrimitives (route locus Patch)
open scoped Classical Schemes Topology AffineRings
set_option autoImplicit false
variable {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}


open BoundaryInvariance (Frame)
open AlgebraicBundle.Arc (logCoord)
open Matrix
variable {d : ℤ} {D : PerversePeriods.Realization P d} {c : ℝ} (u : Frame D c)

variable (B : Motion P X n) (v : Sect P)

def Regular (D : PerversePeriods.Realization P d) := RegularSections.Algebraic D.image v ∧
    ∀ (c : ℝ) (u : Frame D c),∃ r,Extends u B v r

theorem arcs (t : ∀ (c : ℝ) (u : Frame D c),∃ r,Extends u B v r)
    (C : AlgebraicBundle.Chart D.image.M) (i : Fin C.r) : onArcs D.image C (row D.image C v i) := by
  intro p h
  let A : RelativeBetti.DiscMonodromy.Germ C.ring := ⟨p,h⟩
  obtain ⟨c,k,⟨Y⟩⟩ := ((CurveTest.small A.analytic).and (BoundaryRegular.solutions A C.t (C.matrix D.image.F))).exists
  let a : Frame D c := ⟨C,⟨A,k⟩,Y⟩
  obtain ⟨_,s⟩ := t c a
  exact meromorphic a s i

theorem endpoint (p : Fin n → ℂ) (D : PerversePeriods.Realization P d) : Regular B (B.column p) D := by
  have j : ∀ (c : ℝ) (u : Frame D c),∃ r,Extends u B (B.column p) r := fun _ u => ⟨_,column u B p⟩
  refine ⟨(criterion D.image _).mpr (fun C i => ⟨fun y => ?_,arcs B _ j C i⟩),j⟩
  obtain ⟨u⟩ := RationalMorphism.inverse C y
  exact ⟨u,RegularSections.flat D.image C (B.column p) u ⟨_,univ_mem,B.flat p⟩ i⟩

theorem global [Smooth X.hom] [UniversallyClosed X.hom] (t : B.Follows v)
    (D : PerversePeriods.Realization P d) : Regular B v D := by
  have j : ∀ (c : ℝ) (u : Frame D c),∃ r,Extends u B v r := fun _ u => limit u B t
  exact ⟨(criterion D.image _).mpr (fun C i => ⟨interior B D.image C v t i,arcs B v j C i⟩),j⟩

end SharpPeriods.CompactRows
