module

public import PeriodSchmidDisc.Criterion

@[expose] public section

/-!
# A mixed limit in one chart detects admissibility in all charts
-/

noncomputable section

namespace SharpPeriods.SchmidDisc

open Set Function Filter Matrix AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H W loop)
open SchmidGeometric (Frame bar low high)
open Exponential (Mat turn)
open Hodge (Vec)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology Matrix.Norms.Operator
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)


open KashiwaraDisc (Limit)
open RelativeBetti.Monodromy (punctured positive)
open RelativeBetti.DiscMonodromy (Near Meromorphic)
variable {b : ℝ} (g : C(punctured b,Schemes.Point S))

def Once := ∃ (c : ℝ) (u : BoundaryInvariance.Frame D c)
    (J : u.Chart (positive u.r) {0}) (z : ℂ) (a : Path z (z+1)) (ha : upper a),
    Near g u.C.U u.A.toGerm ∧ ∃ Z,Limit T D u.C u.A u.Y J a ha Z

def Every := ∀ (c : ℝ) (u : BoundaryInvariance.Frame D c),
    Near g u.C.U u.A.toGerm → ∀ (e : ℕ) (he : 0<e) (J : u.Chart he {0})
    (z : ℂ) (a : Path z (z+1)) (ha : upper a),∃! Z,Limit T D u.C u.A u.Y J a ha Z

theorem once (m : Meromorphic g) (t : Every T D g) : Once T D g := by
  obtain ⟨c,u,v,⟨J⟩⟩ := (BoundaryInvariance.exists_chart (D := D) g m).exists
  let a : Path Complex.I (Complex.I+1) :=
    { toFun := fun t => Complex.I+(t.val:ℂ)
      continuous_toFun := continuous_const.add (Complex.continuous_ofReal.comp continuous_subtype_val)
      source' := by simp
      target' := by simp }
  have k : upper a := by intro j;change 0<(Complex.I+(j.val:ℂ)).im;simp
  exact ⟨c,u,J,Complex.I,a,k,v,(t c u v _ _ J _ a k).exists⟩

include h
theorem charts (m : Meromorphic g) : (BoundaryMixed.Passes T D g ↔ Once T D g) ∧
    (BoundaryMixed.Passes T D g ↔ Every T D g) := by
  have j : BoundaryMixed.Passes T D g → Every T D g :=
    fun t _ u v _ _ J _ a ha => (criterion T D h u.C u.A u.Y J a ha g v).mp t
  have q : Once T D g → BoundaryMixed.Passes T D g := by
    rintro ⟨_,u,J,_,a,ha,v,x⟩
    exact KashiwaraRank.admissible T D h u.C u.A u.Y J a ha g v x
  exact ⟨⟨(once T D g m) ∘ j,q⟩,⟨j,q ∘ (once T D g m)⟩⟩

theorem all : BoundaryMixed.Both T D ↔ ∀ (c : ℝ) (g : C(punctured c,Schemes.Point S)),Meromorphic g → Once T D g :=
  ⟨fun u c g v => (charts T D h g v).1.mp (u c g v),fun u c g v => (charts T D h g v).1.mpr (u c g v)⟩


end SharpPeriods.SchmidDisc
