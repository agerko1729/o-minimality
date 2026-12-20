module

public import PeriodSaitoInvariant.Betti
public import PeriodSaitoCurve.Theorem

@[expose] public section

/-!
# The rational projector preserves the untwisted Hodge filtration
-/

noncomputable section

namespace SharpPeriods.SaitoInvariant

open Set Function Filter Matrix AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H W loop)
open Exponential (Mat turn)
open Hodge (Vec)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology Matrix.Norms.Operator
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} [NeZero e] {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
local notation "π₀" => part (AdmissibleBetti.TC P (loop D C G Y a ha))
local notation "g₀" => H D C G Y z


open BoundaryCycles (chunk)
open BoundaryEigen (read space)

theorem chunk_mem (j : ℤ) (A : HodgeWeights.Flag P) {x : Fin C.r → ℂ} (w : x∈limit D C G.toGerm Q A) :
    chunk D C G Y Q j x∈limit D C G.toGerm Q A := by
  apply (BoundaryNearby.step D C G Y Q j A _).mpr
  apply BoundaryEigen.project_space
  apply (BoundaryEigen.read_mem _ _ _).mp
  rw [LinearEquiv.apply_symm_apply]
  exact w

theorem retains (A : HodgeWeights.Flag P) :
    MapsTo π₀ ((limit D C G.toGerm Q A).map (g₀).toLinearMap) ((limit D C G.toGerm Q A).map (g₀).toLinearMap) := by
  rintro _ ⟨x,hx,rfl⟩
  let W' := (limit D C G.toGerm Q A).map (g₀).toLinearMap
  have t (j : ℤ) : π₀ (g₀ (chunk D C G Y Q j x))∈W' := by
    have y : g₀ (chunk D C G Y Q j x)∈BoundaryCycles.nearby D C G Y a ha (BoundaryV.index e j) := by
      rw [← BoundaryCycles.phase_betti,← BoundaryCycles.exact_space D C G Y Q j]
      exact ⟨_,BoundaryCycles.chunk_mem _ _ _ _ _ _ _,rfl⟩
    rcases character (AdmissibleBetti.TC P (loop D C G Y a ha)) y with v|v
    · rw [v]
      exact ⟨_,chunk_mem D C G Y Q j A hx,rfl⟩
    rw [v];exact W'.zero_mem
  rw [← BoundaryCycles.recovers D C G Y Q 0 x,map_sum,map_sum]
  exact W'.sum_mem (fun _ _ => t _)

include h in
theorem mixed {Z : Mixed (P.lattice.carrier (KashiwaraDisc.point D C G Y z))}
    (v : KashiwaraDisc.Limit T D C G Y Q a ha Z) :
    Original Z (loop D C G Y a ha) (weights T) (KashiwaraDisc.centers k) := by
  apply original Z (SaitoNearby.canonical T D h C G Y Q a ha v).2
    (BoundaryMixed.admissibleWeights T h) (SaitoNearby.strict_centers T)
  rw [v.1]
  exact fun i => retains D C G Y Q a ha (T.G i)


end SharpPeriods.SaitoInvariant
