module

public import PeriodWeightRetractions
public import PeriodSaitoDegree

@[expose] public section

/-!
# The horizontal Hodge spaces in a logarithmic frame have locally constant dimension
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
abbrev Ω := ↥Hodge.upper
theorem domain : IsOpen Hodge.upper := isOpen_lt continuous_const Complex.continuous_im
instance : LocallyCompactSpace Ω := domain.locallyCompactSpace
instance : LocallyConnectedSpace Ω := domain.locallyConnectedSpace
instance : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp
  (convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear 0).isPreconnected
instance : Nonempty Ω := ⟨⟨Complex.I,by change 0<Complex.I.im;simp⟩⟩

variable (B : HodgeWeights.Flag P)
abbrev F (w : ℂ) := flatSpace D.image (BoundaryTransport.pull D C G Y) B w
theorem dim (w : ℂ) : Module.finrank ℂ (F D C G Y B w)=MixedFlags.rank B (ξ w) := by
  change Module.finrank ℂ ↥(Submodule.comap (E w).toLinearMap (B (ξ w)))=_
  rw [Submodule.comap_equiv_eq_map_symm,LinearEquiv.finrank_map_eq]

theorem nearby (b : HodgeFlags.Step D.image B) (x : Ω) :
    ∀ᶠw : Ω in 𝓝 x,Module.finrank ℂ (F D C G Y B w)≤Module.finrank ℂ (F D C G Y B x) := by
  obtain ⟨U,g,m⟩ := MixedFlags.area (MixedFlags.locally_constant _ _ b (ξ x.val))
  have p : ContinuousAt (fun w:Ω => ξ w) x :=
    (HodgeComparison.curve_continuous ((BoundaryTransport.pull D C G Y).analytic _ x.prop)).comp continuous_subtype_val.continuousAt
  obtain ⟨A,j,u,t⟩ := exists_isAffineOpen_mem_and_subset g
  filter_upwards [p ((Op.open_locus ⟨A,j⟩).mem_nhds u)] with w h
  rw [dim,dim,m _ (t h)]


end SharpPeriods.SaitoSplit
