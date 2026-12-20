module

public import PeriodSaitoDetection.Arrow
public import PeriodHodgeIncidence.Avoid

@[expose] public section

/-!
# Holomorphic generators for the Hodge filtration over the entire upper half-plane
-/

noncomputable section

namespace SharpPeriods.SaitoDetection

open Set Function Filter Matrix AlgebraicGeometry GeometricPeriods DeligneGeometry
open BoundaryTransport (loop H)
open RelativeBetti.Monodromy (upper punctured)
open RelativeBetti.DiscMonodromy (Near Meromorphic)
open MixedComparison (V)
open BoundaryInvariance (Frame)
open BoundaryProjection (Map)
open BoundaryProjection.Map (Relates MatrixOf)
open SaitoDegree (data original)
open KashiwaraDisc (F point Limit)
open scoped Schemes Classical Topology
set_option autoImplicit false
variable {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {l m : ℕ} {k j : ℕ → ℤ} {d s : ℤ}
  (T : MixedFlags.System P l k) (R : MixedFlags.System Q m j)
  {D : PerversePeriods.Realization P d} {E : PerversePeriods.Realization Q s}
  (h : MixedFlags.Accepted T D) (g : MixedFlags.Accepted R E)
  {c : ℝ} (u : Frame D c) (v : Frame E c) (B : MatrixOf u v)
  {e : ℕ} {he : 0<e} (U : u.Chart he {0}) (Y : v.Chart he {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
local notation "ξ" => point D (BoundaryInvariance.Frame.C u) (BoundaryInvariance.Frame.A u) (BoundaryInvariance.Frame.Y u)
local notation "η" => point E (BoundaryInvariance.Frame.C v) (BoundaryInvariance.Frame.A v) (BoundaryInvariance.Frame.Y v)
local notation "H₁" => H D (BoundaryInvariance.Frame.C u) (BoundaryInvariance.Frame.A u) (BoundaryInvariance.Frame.Y u)
local notation "H₂" => H E (BoundaryInvariance.Frame.C v) (BoundaryInvariance.Frame.A v) (BoundaryInvariance.Frame.Y v)

open BoundaryProjection (Inter)
open SaitoSubvariation (linear at_frame)
open SaitoSplit (Ω)
open Hodge (Vec)
open RationalHodge (fractions)
open SaitoExact (RationalMap)


open AlgebraicBundle
open BoundaryFlag (rows)
open HodgeIncidence (Bundle sections)
open SaitoSplit (read)
abbrev row (b : Fin u.r → u.C.ring) (x : ℂ) :=
  rows (u.A.point (Complex.exp (Arc.logCoord c x))).toRingHom _ b ᵥ* u.Y.Y (Arc.logCoord c x)

theorem reads (w : Fin u.r → u.C.ring) : AnalyticOnNhd ℂ (row u w) Hodge.upper := by
  intro x r
  have t : AnalyticAt ℂ (Arc.logCoord c) x := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have k := Arc.left (c:=c) r
  have y (i) : AnalyticAt ℂ (fun z => u.A.point (Complex.exp (Arc.logCoord c z)) (w i)) x :=
    (BoundaryTransport.analytic u.C u.A k _).comp_of_eq (t.cexp) rfl
  have m (i j) : AnalyticAt ℂ (fun z => u.Y.Y (Arc.logCoord c z) i j) x := by
    have a := (BoundaryTransport.hol u.C D.image.F u.A u.Y (Pi.single j 1) k i).comp_of_eq t rfl
    simpa only [Function.comp_def,BoundaryTransport.col,mulVec_single_one,Matrix.col_apply] using a
  apply analyticAt_pi_iff.mpr
  intro j
  exact Finset.analyticAt_fun_sum Finset.univ (fun i _ => (y i).mul (m i j))

variable (p : ℤ)
include h
theorem spans {x : ℂ} (r : x∈Hodge.upper) : filtration T u x p=Submodule.span ℂ
    ((fun w => row u w x) '' (BoundaryMixed.sections D.image u.C (T.G p) : Set (Fin u.r → u.C.ring))) :=
  SaitoSplit.generators D u.C u.A u.Y _ (h.filtered.step p) ⟨x,r⟩

theorem rank : IsLocallyConstant (fun x : Ω => Module.finrank ℂ (filtration T u x p)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  obtain ⟨J,v,m⟩ := MixedFlags.area (MixedFlags.locally_constant _ _ (h.filtered.step p) (ξ x.val))
  have w : ContinuousAt (fun w:Ω => ξ w) x :=
    (HodgeComparison.curve_continuous ((BoundaryTransport.pull D u.C u.A u.Y).analytic _ x.prop)).comp
      continuous_subtype_val.continuousAt
  obtain ⟨A,t,b,r⟩ := exists_isAffineOpen_mem_and_subset v
  filter_upwards [w ((AlgebraicBundle.Op.open_locus ⟨A,t⟩).mem_nhds b)] with z a
  change Module.finrank ℂ (SaitoSplit.F D u.C u.A u.Y _ z)=Module.finrank ℂ (SaitoSplit.F D u.C u.A u.Y _ x)
  rw [SaitoSplit.dim,SaitoSplit.dim,m _ (r a)]

theorem bundle : Bundle Hodge.upper (fun x => filtration T u x p) := by
  refine ⟨fun x s => ?_,fun x s y t => (rank T h u p).apply_eq_of_preconnectedSpace ⟨x,s⟩ ⟨y,t⟩⟩
  change filtration T u x p ≤ _
  rw [spans T h u p s,Submodule.span_le]
  rintro _ ⟨w,r,rfl⟩
  refine ⟨row u w,reads u w,fun y t => ?_,rfl⟩
  change row u w y∈filtration T u y p
  rw [spans T h u p t]
  exact Submodule.subset_span ⟨w,r,rfl⟩


end SharpPeriods.SaitoDetection
