module

public import PeriodSaitoInvariant.Pull

@[expose] public section

/-!
# Comparison of the direct image weights on grade zero with the rational gluing formula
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


open BoundaryMinimal (grade)
variable (t : BoundaryNearby.Passes T D C G.toGerm.germ)
include h v w

theorem shifted (i : ℤ) :
    (KashiwaraGlue.openStar (BoundaryV.N s (0+1)) (SaitoVanishing.nearby L) M i).map j =
      I₁⊓openStar N U Z.W i := by
  have p := (mixed T D h C G Y Q a ha w).act
  rw [p.formula]
  change (((SaitoVanishing.nearby L (i-1)).map (BoundaryV.N s (0+1))) ⊔
    (M (i-2) ⊓ SaitoVanishing.nearby L (i-1))).map j=_
  rw [Submodule.map_sup,BoundaryFiltered.map_intertwines j (BoundaryV.N s (0+1)) N
    (neg_ne_zero.mpr Exponential.turn_ne_zero) v.1.1,
    ← pulled T D h C G Y Q a ha u v,← pulled_M T D h C G Y Q a ha u v Z w,
    ← Submodule.comap_inf,maps_step,maps_step]

omit v in
theorem range_log : (BoundaryCycles.nearby D C G Y a ha (0+1)).map N=I₁⊓(N).range := by
  have p := (mixed T D h C G Y Q a ha w).act
  have a' := restrict_image R N p.commute (X:=⊤) (fun _ _ => Submodule.mem_top)
  rw [space]
  simpa only [inf_top_eq,Submodule.map_top] using a'

include t
theorem direct_weights (i : ℤ) :
    (grade A 0 (SaitoCurve.star T D C G.toGerm.germ i)).map J=I₁⊓openStar N U Z.W i := by
  have r := (SaitoCurve.input T D h C G.toGerm.germ t).result
  rw [fromVanishing,Submodule.map_comp,SaitoCurve.star,r.adjacent]
  exact shifted T D h C G Y Q a ha u v Z w i

theorem image_weights (i : ℤ) :
    (grade A 0 (SaitoCurve.middle T D C G.toGerm.germ i)).map J=I₁⊓(openStar N U Z.W i⊓(N).range) := by
  have r := (SaitoCurve.input T D h C G.toGerm.germ t).result
  rw [SaitoCurve.middle,(r.imageGrade _).2.2,← (r.directGrade _).2.2,← BoundaryMinimal.vanishing s,
    Submodule.map_inf _ v.2.1,v.2.2.1]
  change (grade A 0 (SaitoCurve.star T D C G.toGerm.germ i)).map J ⊓ _=_
  rw [direct_weights T D h C G Y Q a ha u v Z w t,range_log T D h C G Y Q a ha Z w]
  rw [inf_inf_inf_comm,inf_idem]


end SharpPeriods.SaitoInvariant
