module

public import PeriodSaitoDegree.Stability
public import PeriodSaitoNearby.Disc

@[expose] public section

/-!
# Boundary specialization preserves total degree even before either admissibility test
-/

noncomputable section

namespace SharpPeriods.SaitoDegree

open Set Function Filter AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H loop)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
open KashiwaraNumbers (dim jump Balanced)
open KashiwaraDisc (F point centers Limit Graded)
open scoped CurveTest CurveTest.DiscGerm
open FiltrationDegree (rank reverse reverse_bounded)
open KashiwaraWeights (Chain steps)
open KashiwaraRank (varies variesW central centralW)
local notation "ξ" => point D C G Y z
local notation "γ" => loop D C G Y a ha
local notation "V" => H D C G Y z


local notation "P₀" => central T D C G Y Q
local notation "W₀" => centralW T D C G Y Q
local notation "C₀" => centers (l:=l) k
include h
theorem constant : ∀ᶠ t in 𝓝[≠] (0:ℂ),variesW T D C G Y Q t=W₀ := by
  filter_upwards [BoundaryDisc.near (c:=c/e)] with t ht
  funext i
  have w := (BoundaryMixed.admissibleWeights T h).parallel i
  exact (BoundaryTransport.untwisted D C G Y Q w BoundaryLattice.zero_separate ht).trans
    (BoundaryTransport.limit D C G Y Q w BoundaryLattice.zero_separate (BoundaryMixed.weight T h i)).symm

theorem central_degree :
    FiltrationDegree.weight (steps W₀ C₀) ⊤+2*FiltrationDegree.weight (reverse P₀) ⊤=0 := by
  obtain ⟨down,up,first,last,x,y⟩ := BoundaryConnection.graded T D h C G.toGerm Q
  have m := reverse_bounded P₀ down ⟨first,last⟩
  have w : Chain W₀ C₀ := ⟨x,y,up,SaitoNearby.strict_centers T⟩
  have v (t : ℂ) : Monotone (reverse (varies T D C G Y Q t)) := by
    intro i j u
    exact Submodule.map_mono (Submodule.map_mono (BoundaryMixed.decreases T h (neg_le_neg u) _))
  have f := stable (𝓝[≠] (0:ℂ)) _ m (Eventually.of_forall v)
    (fun i => KashiwaraRank.fixed (BoundaryMixed.realizes_frame D C G.toGerm Q (h.filtered.step (-i))))
  obtain ⟨t,u,p,g⟩ := (f.and ((constant T D h C G Y Q).and (KashiwaraRank.nearby T D h C G Y Q))).exists
  rw [p] at g
  rw [←u.2]
  exact balanced w.bounded u.1 (symmetry w g)


end SharpPeriods.SaitoDegree
