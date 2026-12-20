module

public import PeriodSaitoInvariant.Eigenspace

@[expose] public section

/-!
# Specialized weights, Hodge and relative filtration as pullbacks from the Betti limit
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
open BoundaryV (induced forward)
open BoundaryFiltered (fromVanishing intoBetti)
open KashiwaraDisc (point Limit centers)
open KashiwaraGlue (openStar)
open SaitoCurve (star middle)
local notation "γ" => loop D C G Y a ha
local notation "A" => BoundaryMixed.matrix D C (RelativeBetti.DiscMonodromy.Germ.germ (BoundaryTransport.Tube.toGerm G))
local notation "R" => AdmissibleBetti.TC P γ
local notation "N" => AdmissibleBetti.NC P γ
local notation "I₁" => fixed R
local notation "U" => KashiwaraWeights.steps (weights T (point D C G Y z)) (centers k)
local notation "L" => SaitoCurve.W T D C (RelativeBetti.DiscMonodromy.Germ.germ (BoundaryTransport.Tube.toGerm G))
local notation "M" => SaitoCurve.M T D C (RelativeBetti.DiscMonodromy.Germ.germ (BoundaryTransport.Tube.toGerm G)) (0+1)
local notation "s" => BoundaryNearby.regular D C (RelativeBetti.DiscMonodromy.Germ.germ (BoundaryTransport.Tube.toGerm G))
open scoped CurveTest CurveTest.DiscGerm
variable (u : BoundaryV.Gr (BoundaryMixed.matrix D C G.toGerm.germ) (0+1) ≃ₗ[ℂ] ↥(BoundaryCycles.nearby D C G Y a ha (0+1)))
  (v : BoundaryFiltered.Identifies T D h C G Y Q a ha u)
  (Z : Mixed (P.lattice.carrier (point D C G Y z))) (w : Limit T D C G Y Q a ha Z)
local notation "j" => intoBetti D C G Y a ha u
local notation "J" => fromVanishing D C G Y a ha u


omit [NeZero e]
include v
theorem pulled (i : ℤ) : (U i).comap j=SaitoVanishing.nearby («A»:=A) L i := by
  have t := BoundaryMixed.admissibleWeights T h
  let x : KashiwaraWeights.Chain (weights T (point D C G Y z)) (centers k) :=
    ⟨t.first _,t.last _,t.increases _,SaitoNearby.strict_centers T⟩
  have y := SaitoCurve.chain T D h C G.toGerm.germ
  have e := SaitoVanishing.induced_chain («A»:=A) y (0+1)
  have r := SaitoVanishing.chain_map x e (fun X => X.comap j)
    (fun b => Submodule.ext (fun c' => v.1.2.2.1 b c')) i
  exact r.trans (congrFun (SaitoVanishing.indexed y _) i).symm

include w
theorem pulled_M (i : ℤ) : (Z.W i).comap j=M i := by
  have z' := (SaitoNearby.canonical T D h C G Y Q a ha w).2.comparison
  have m := (AdmissibleBetti.result (BoundaryMixed.admissibleWeights T h)
    (KashiwaraDisc.conclusion D C G Y a ha)).solution Z.W
  rw [z']
  exact Submodule.ext (fun x => v.1.2.2.2 (m.mp w.2.1).1 i x)

theorem pulled_F (i : ℤ) : (Z.F i).comap j=induced A (0+1) (BoundaryMixed.flagF T D C G.toGerm.germ i) := by
  rw [w.1]
  ext x
  change j x ∈ (limit D C G.toGerm Q (T.G i)).map (g₀).toLinearMap ↔ _
  rw [Submodule.mem_map_equiv]
  exact v.1.2.1 _ _


end SharpPeriods.SaitoInvariant
