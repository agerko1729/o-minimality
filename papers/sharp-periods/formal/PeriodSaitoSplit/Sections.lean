module

public import PeriodSaitoSplit.Upper

@[expose] public section

/-!
# Algebraic generators in a horizontal frame give continuous sections
-/

noncomputable section

namespace SharpPeriods.SaitoSplit

open Set Function Filter Matrix AlgebraicGeometry AlgebraicBundle GeometricPeriods
open BoundaryTransport (Tube H W loop)
open BoundaryMixed (weights limit Solution)
open Hodge (Vec)
open MixedComparison (V)
open KashiwaraDisc (point)
open RelativeBetti.Monodromy (upper)
open WeightRetractions (Bundle Preserves Retracts)
open scoped Schemes Classical Topology Matrix.Norms.Operator
set_option autoImplicit false
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)

open BoundaryTransport (flatSpace)
open RationalHodge (Agrees)
local notation "ξ" => point D C G Y
local notation "E" => H D C G Y
local notation "L" => W D C G Y T Q
open BoundaryFlag (rows)
abbrev q (x : Ω) := G.point (Complex.exp (Arc.logCoord c x))
abbrev read (u : Fin C.r → C.ring) (x : Ω) := rows (q D C G x).toRingHom _ u ᵥ* Y.Y (Arc.logCoord c x)

theorem reads (u : Fin C.r → C.ring) (x : Ω) : ContinuousAt (read D C G Y u) x := by
  have v : ContinuousAt (fun z : Ω => Arc.logCoord c z) x :=
    continuousAt_const.add (continuousAt_const.mul continuous_subtype_val.continuousAt)
  have s := Arc.left (c:=c) x.prop
  have t (i) : ContinuousAt (fun w : Ω => q D C G w (u i)) x :=
    (BoundaryTransport.analytic C G s _).continuousAt.tendsto.comp (Complex.continuous_exp.continuousAt.tendsto.comp v.tendsto)
  have m (i j) : ContinuousAt (fun w : Ω => Y.Y (Arc.logCoord c w) i j) x := by
    have p := (BoundaryTransport.hol C D.image.F G Y (Pi.single j 1) s i).continuousAt.comp_of_eq v rfl
    simpa only [Function.comp_def,BoundaryTransport.col,mulVec_single_one,Matrix.col_apply] using p
  apply continuousAt_pi.mpr
  intro j
  exact tendsto_finsetSum Finset.univ (fun i _ => (t i).mul (m i j))

variable (B : HodgeWeights.Flag P) (b : HodgeFlags.Step D.image B)
include b
theorem generators (x : Ω) : F D C G Y B x=Submodule.span ℂ
    ((fun u => read D C G Y u x) '' (BoundaryMixed.sections D.image C B:Set (Fin C.r → C.ring))) := by
  rw [F,BoundaryTransport.spatial D.image C G Y x.prop,
    ←BoundaryMixed.fibers D.image C _ ((MixedFlags.step_iff _ _).mp b).1]
  unfold BoundaryDensity.values BoundaryFlag.span
  rw [Submodule.map_span,image_image]
  rfl

theorem bundle : Bundle (fun x : Ω => F D C G Y B x) := by
  refine ⟨fun x => ?_,nearby D C G Y B b⟩
  change F D C G Y B x≤_
  rw [generators D C G Y B b x,Submodule.span_le]
  rintro _ ⟨u,s,rfl⟩
  refine ⟨read D C G Y u,fun w => ?_,reads D C G Y u x,rfl⟩
  change _∈F D C G Y B w
  rw [generators D C G Y B b w]
  exact Submodule.subset_span ⟨u,s,rfl⟩


end SharpPeriods.SaitoSplit
