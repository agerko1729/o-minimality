module

public import PeriodSaitoInvariant.Shifted

@[expose] public section

/-!
# Joint rational weight and Hodge specialization at the exceptional grade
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
open BoundaryFiltered (graded term)
open BoundaryV (V higher)
local notation "B" => RelativeBetti.DiscMonodromy.Germ.germ (BoundaryTransport.Tube.toGerm G)
local notation "f" => BoundaryFiltered.hodge T D h C B
include v w
omit [NeZero e] in
theorem direct_F (i : ℤ) : (graded 0 f (V A 0) i).map J=I₁⊓Z.F i := by
  rw [fromVanishing,Submodule.map_comp,BoundaryFiltered.logarithmic _ _ _ le_rfl,
    BoundaryFiltered.coordinate,← pulled_F T D h C G Y Q a ha u v Z w,maps_step]

theorem image_F (i : ℤ) : (graded 0 f (higher A 0) i).map J=I₁⊓(Z.F i⊓(N).range) := by
  rw [v.2.2.2,BoundaryFiltered.limitSpace,space,← Submodule.map_equiv_eq_comap_symm]
  change (I₁⊓KashiwaraDisc.F T D C G Y Q z (i+1)).map N=_
  have a' := mixed T D h C G Y Q a ha w
  have z' := (SaitoNearby.canonical T D h C G Y Q a ha w).2.nearby.log
  rw [← w.1,restrict_image R N a'.act.commute (a'.projector.hodge _),(z'.strict _).1]
  change I₁⊓(Z.F (i+1-1)⊓(N).range)=_
  rw [add_sub_cancel_right]

variable (t : BoundaryNearby.Passes T D C G.toGerm.germ)
include t
theorem direct_joint (i p : ℤ) :
    (grade A 0 (term f (V A 0) p⊓SaitoCurve.star T D C B i)).map J=Z.F p⊓(I₁⊓openStar N U Z.W i) := by
  have r := ((SaitoCurve.open_iff T D h C B _).mpr ⟨t,rfl⟩).1
  have v' := (SaitoCurve.all T D h C B _ _ (Or.inl rfl) r).1
  rw [v',Submodule.map_inf _ v.2.1,direct_F T D h C G Y Q a ha u v Z w,
    direct_weights T D h C G Y Q a ha u v Z w t,inf_inf_inf_comm,inf_idem,inf_left_comm]

theorem image_joint (i p : ℤ) :
    (grade A 0 (term f (higher A 0) p⊓SaitoCurve.middle T D C B i)).map J=
      Z.F p⊓(I₁⊓(openStar N U Z.W i⊓(N).range)) := by
  have r := ((SaitoCurve.image_iff T D h C B _).mpr ⟨t,rfl⟩).1
  have v' := (SaitoCurve.all T D h C B _ _ (Or.inr rfl) r).1
  rw [v',Submodule.map_inf _ v.2.1,image_F T D h C G Y Q a ha u v Z w,
    image_weights T D h C G Y Q a ha u v Z w t,inf_inf_inf_comm,inf_idem,inf_inf_inf_comm,inf_idem,
    inf_assoc,inf_left_comm]


end SharpPeriods.SaitoInvariant
