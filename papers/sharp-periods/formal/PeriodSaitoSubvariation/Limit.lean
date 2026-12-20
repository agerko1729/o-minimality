module

public import PeriodSaitoSubvariation.Arrow

@[expose] public section

/-!
# Betti morphisms preserve the Hodge specialization and normalized logarithms
-/

noncomputable section

namespace SharpPeriods.SaitoSubvariation

open Set Function Filter AlgebraicGeometry GeometricPeriods DeligneGeometry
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
  (f : Map P Q) (T : MixedFlags.System P l k) (R : MixedFlags.System Q m j)
  {D : PerversePeriods.Realization P d} {E : PerversePeriods.Realization Q s}
  (h : MixedFlags.Accepted T D) (g : MixedFlags.Accepted R E)
  {c : ℝ} (u : Frame D c) (v : Frame E c) {B : MatrixOf u v} (t : f.Connects u v B)
  {e : ℕ} {he : 0<e} (U : u.Chart he {0}) (Y : v.Chart he {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
local notation "ξ" => point D (BoundaryInvariance.Frame.C u) (BoundaryInvariance.Frame.A u) (BoundaryInvariance.Frame.Y u)
local notation "η" => point E (BoundaryInvariance.Frame.C v) (BoundaryInvariance.Frame.A v) (BoundaryInvariance.Frame.Y v)
local notation "H₁" => H D (BoundaryInvariance.Frame.C u) (BoundaryInvariance.Frame.A u) (BoundaryInvariance.Frame.Y u)
local notation "H₂" => H E (BoundaryInvariance.Frame.C v) (BoundaryInvariance.Frame.A v) (BoundaryInvariance.Frame.Y v)
variable (w : Maps f T R)
local notation "P₁" => F T D (BoundaryInvariance.Frame.C u) (BoundaryInvariance.Frame.A u) (BoundaryInvariance.Frame.Y u) U z
local notation "P₂" => F R E (BoundaryInvariance.Frame.C v) (BoundaryInvariance.Frame.A v) (BoundaryInvariance.Frame.Y v) Y z
local notation "L₁" => data T D h (BoundaryInvariance.Frame.C u) (BoundaryInvariance.Frame.A u) (BoundaryInvariance.Frame.Y u) U a ha
local notation "L₂" => data R E g (BoundaryInvariance.Frame.C v) (BoundaryInvariance.Frame.A v) (BoundaryInvariance.Frame.Y v) Y a ha
local notation "A" => linear u v B z


include h g t w
theorem preserves (p : ℤ) : MapsTo A (P₁ p) (P₂ p) := by
  have j := f.actual u v U Y t BoundaryLattice.zero_separate (T.G p)
  have j' : ∀ᶠ x in 𝓝[≠] (0:ℂ),(u.Actual U (T.G p) x).map B≤v.Actual Y (R.G p) x := by
    filter_upwards [j] with x hx
    rw [hx]
    exact Submodule.map_mono (Submodule.map_mono (Submodule.map_le_iff_le_comap.mpr (w.hodge _ _)))
  have q := BoundaryProjection.below B (BoundaryMixed.realizes_frame D _ _ U (h.filtered.step p))
    (BoundaryMixed.realizes_frame E _ _ Y (g.filtered.step p)) j'
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨B x,q ⟨x,hx,rfl⟩,(at_frame u v B z x).symm⟩

theorem acts : SaitoExact.Maps A L₁ L₂ := by
  have q : 0<z.im := a.source ▸ ha 0
  have y := identical f T R (identifies f u v t q) w
  refine ⟨y.1,fun x => ?_,y.2.1,preserves f T R h g u v t U Y w⟩
  obtain ⟨x,rfl⟩ := (H₁ z).surjective x
  change A (AdmissibleBetti.NC P _ (H₁ z x))=AdmissibleBetti.NC Q _ (A (H₁ z x))
  rw [BoundaryTransport.log D _ _ _ U a ha,at_frame,at_frame,BoundaryTransport.log E _ _ _ Y a ha,map_smul]
  have j : B (U.B.vecMulLinear x)=Y.B.vecMulLinear (B x) :=
    f.intertwines u v U Y t BoundaryLattice.zero_separate x
  rw [j]


end SharpPeriods.SaitoSubvariation
