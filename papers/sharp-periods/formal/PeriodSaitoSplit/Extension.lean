module

public import PeriodSaitoSplit.Residue

@[expose] public section

/-!
# The canonical rational projection preserves the untwisted filtrations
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
open BoundaryProjection (Inter)
variable {i : Fin (l+1)} (s : Split T i) (f : Module.End ℂ (Vec C.r))
  (b : ∀w:Ω,Lift T D C G Y Q i w f)
open BoundaryMixed (actual)
local notation "A" => actual D C G.toGerm Q
include h s b
theorem projects (p : ℤ) (hz : z∈BoundaryDisc.puncture (c/e)) : MapsTo f (A (T.G p) z) (A (T.G p) z) := by
  let w := (e:ℂ)*Complex.log z
  obtain ⟨t,u,v⟩ := BoundaryTransport.logs (BoundaryDisc.upstairs he (BoundaryDisc.real_log hz))
  have j : Complex.exp w=z^e := by rw [show w=(e:ℂ)*Complex.log z from rfl,Complex.exp_nat_mul,Complex.exp_log hz.1]
  have r := BoundaryTransport.spatial D.image C G Y u (T.G p)
  rw [v,show (e:ℂ)*Complex.log z=w from rfl,j] at r
  have a : A (T.G p) z=(Flag T D C G Y t p).map (BoundaryDisc.power Q.B (-Complex.log z)).vecMulLinear := by
    change (BoundaryMixed.atFiber D.image C (G.point (z^e)) (T.G p)).map
      (Y.Y w * BoundaryDisc.power Q.B (-Complex.log z)).vecMulLinear=_
    rw [BoundaryTransport.vec_product,←r]
  rw [a]
  rintro _ ⟨x,k,rfl⟩
  exact ⟨f x,(b ⟨t,u⟩).2.2 p k,((residue T D h C G Y Q s f b).power _ x).symm⟩

omit s b
theorem carries : L i=BoundaryTransport.carried D C G Y (T.W i) :=
  BoundaryTransport.limit D C G Y Q (h.parallel i) BoundaryLattice.zero_separate (BoundaryMixed.weight T h i)

include s
theorem rank (p : ℤ) : BoundarySpaces.StableDimension (A (T.G p)) (A (T.W i))
    (limit D C G.toGerm Q (T.G p)) (L i) := by
  obtain ⟨u,a,_⟩ := horizontal T D h C G Y Q i s
  have t := WeightRetractions.constant_rank (BoundaryMixed.realizes_frame D C G.toGerm Q (h.filtered.step p))
    (a ⟨Complex.I,Hodge.i_upper⟩).1 (Eventually.mono (BoundaryDisc.near (c:=c/e)) (fun _ v => projects T D h C G Y Q s u a p v))
  filter_upwards [t,BoundaryDisc.near (c:=c/e)] with w v g
  rw [BoundaryTransport.untwisted D C G Y Q (h.parallel i) BoundaryLattice.zero_separate g,←carries T D h C G Y Q]
  exact v


end SharpPeriods.SaitoSplit
