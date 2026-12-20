module

public import PeriodCompactRows.Limit
public import PeriodBoundaryProjection.Frames

@[expose] public section

/-!
# Invariant vectors lie in the kernel of every normalized residue at zero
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


open Matrix BoundaryLattice Exponential
open BoundaryProjection (Inter)
open BoundaryDisc (power)
open scoped Matrix.Norms.Operator
variable {r : ℕ} {B : Mat r} {I : Set ℚ} {v : Vec r}

theorem invariant (hi : Separate I) (k : 0∈I) (h : Labels I B) (t : v ᵥ* power B turn=v) :
    v ᵥ* B=0 ∧ ∀ w,v ᵥ* power B w=v := by
  let e : Vec 1 →ₗ[ℂ] Vec r := (LinearMap.proj (R:=ℂ) (φ:=fun _ : Fin 1 => ℂ) 0).smulRight v
  have p (w : ℂ) : power (0 : Mat 1) w=1 := by simp [power]
  have j : Inter e (power (0 : Mat 1) turn) (power B turn) := by
    intro a
    rw [p,vecMul_one]
    change _=(a 0 • v) ᵥ* _
    rw [smul_vecMul,t];rfl
  have g := j.residue hi ((nil_labels (show IsNilpotent (0:Mat 1) from ⟨1,pow_one _⟩)).mono
    (singleton_subset_iff.mpr k)) h
  have a : e 1=v := one_smul ℂ v
  refine ⟨?_,fun w => ?_⟩
  · rw [←a,←g,vecMul_zero,map_zero]
  rw [←a,←g.power w,p,vecMul_one]

theorem iterate {M : Mat r} (t : v ᵥ* M=v) (e : ℕ) : v ᵥ* M^e=v := by
  induction e with
  | zero => rw [pow_zero,vecMul_one]
  | succ e ih => rw [pow_succ,←vecMul_vecMul,ih,t]

theorem covered {A : ℂ → Mat r} {c : ℝ} {Y : Disc.LogSolution A c} {e : ℕ} {he : 0<e}
    (Q : Chart (BoundaryDisc.ramify Y he) {0}) (t : v ᵥ* Y.M=v) :
    v ᵥ* Q.B=0 ∧ ∀ w,v ᵥ* power Q.B w=v :=
  invariant zero_separate (mem_singleton _) Q.labels (by rw [Q.deck];exact iterate t e)

end SharpPeriods.CompactRows
