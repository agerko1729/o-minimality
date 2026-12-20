module

public import PeriodCompactRows.Center

@[expose] public section

/-!
# Global regularity and limiting values for relative Betti periods on a fixed proper space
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

structure Claims : Prop where
  geometric : ∀ {S X : Space} [Smooth S.hom] [Smooth X.hom] [UniversallyClosed X.hom] [T2Space (Point X)]
    {P : Pair S} {n : ℕ} (L : CompactMotion.Marking P.space (points X) n) (b : Fin n → (S ⟶ X)),
    (∀ j x,L.mark j x=along (b j) x) → ∀ (f : Raw (points X) 1) (t : diff f=0),RelativePotential.Analytic f →
    ∀ {d : ℤ} (D : PerversePeriods.Realization (first P) d),
      (∀ p,Regular (motion L b) ((motion L b).column p) D) ∧ Regular (motion L b) (fun x => L.period x f t) D
  special : ∀ {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ} {d : ℤ} {D : PerversePeriods.Realization P d}
    {c : ℝ} (u : Frame D c) {B : Motion P X n} {v : Sect P} {r : ℂ → Vec u.C.r},Extends u B v r →
    (∀ s,Extends u B v s → r 0=s 0) ∧
    ∀ {e : ℕ} {he : 0<e} {I : Set ℚ},BoundaryLattice.Separate I → 0∈I → ∀ (Q : u.Chart he I)
      (F : HodgeWeights.Flag P),HodgeFlags.Step D.image F → (∀ x,v x∈F x) → r 0∈u.Limit Q F

theorem verified : Claims where
  geometric L b k f t h _ D := ⟨fun p => endpoint _ p D,global _ _ (follows L b k f t h) D⟩
  special u _ _ _ t := ⟨fun _ => unique u t,fun h g Q _ s m => belongs u t h g Q s m⟩

end SharpPeriods.CompactRows
