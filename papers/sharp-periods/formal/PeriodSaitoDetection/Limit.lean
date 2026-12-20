module

public import PeriodSaitoDetection.Arrow

@[expose] public section

/-!
# A horizontal comparison on a ramified disc induces a comparison on its limiting data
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

local notation "P₁" => F T D (BoundaryInvariance.Frame.C u) (BoundaryInvariance.Frame.A u) (BoundaryInvariance.Frame.Y u) U z
local notation "P₂" => F R E (BoundaryInvariance.Frame.C v) (BoundaryInvariance.Frame.A v) (BoundaryInvariance.Frame.Y v) Y z
local notation "L₁" => data T D h (BoundaryInvariance.Frame.C u) (BoundaryInvariance.Frame.A u) (BoundaryInvariance.Frame.Y u) U a ha
local notation "L₂" => data R E g (BoundaryInvariance.Frame.C v) (BoundaryInvariance.Frame.A v) (BoundaryInvariance.Frame.Y v) Y a ha
local notation "A" => linear u v B z



theorem actual {w : ℂ} (q : w∈BoundaryDisc.puncture (c/e)) (b : 0<z.im)
    (t : AlgebraicBundle.Arc.logCoord c z=(e:ℂ)*Complex.log w) (p : ℤ) :
    u.Actual U (T.G p) w=(filtration T u z p).map (BoundaryDisc.power U.B (-Complex.log w)).vecMulLinear := by
  have r := BoundaryTransport.spatial D.image u.C u.A u.Y b (T.G p)
  rw [t,Complex.exp_nat_mul,Complex.exp_log q.1] at r
  change (BoundaryMixed.atFiber D.image u.C (u.A.point (w^e)) (T.G p)).map
    (u.Y.Y _ * BoundaryDisc.power U.B (-Complex.log w)).vecMulLinear=_
  rw [BoundaryTransport.vec_product,←r]

variable (t : Constant T R u v B U Y) (b : Inter B U.B Y.B)
include h g t b
theorem hodge (p : ℤ) : MapsTo A (P₁ p) (P₂ p) := by
  have w : ∀ᶠ x in 𝓝[≠] (0:ℂ),(u.Actual U (T.G p) x).map B≤v.Actual Y (R.G p) x := by
    filter_upwards [BoundaryDisc.near (c:=c/e)] with x hx
    obtain ⟨y,hy,vy⟩ := BoundaryTransport.logs (BoundaryDisc.upstairs he (BoundaryDisc.real_log hx))
    rw [actual T u U hx hy vy,actual R v Y hx hy vy]
    rintro _ ⟨_,⟨d,a,rfl⟩,rfl⟩
    exact ⟨B d,(t y hy).2.2 p a,(b.power _ _).symm⟩
  have q := BoundaryProjection.below B (BoundaryMixed.realizes_frame D _ _ U (h.filtered.step p))
    (BoundaryMixed.realizes_frame E _ _ Y (g.filtered.step p)) w
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨B x,q ⟨x,hx,rfl⟩,(at_frame u v B z x).symm⟩

theorem acts : SaitoExact.Maps A L₁ L₂ := by
  have q : 0<z.im := a.source ▸ ha 0
  have i := (identifies T R h g u v B U Y q).mp (t z q)
  refine ⟨i.1,fun x => ?_,i.2.1,hodge T R h g u v B U Y t b⟩
  obtain ⟨x,rfl⟩ := (H₁ z).surjective x
  change A (AdmissibleBetti.NC P _ (H₁ z x))=AdmissibleBetti.NC Q _ (A (H₁ z x))
  rw [BoundaryTransport.log D _ _ _ U a ha,at_frame,at_frame,BoundaryTransport.log E _ _ _ Y a ha,map_smul]
  rw [show B (U.B.vecMulLinear x)=Y.B.vecMulLinear (B x) from b x]


end SharpPeriods.SaitoDetection
