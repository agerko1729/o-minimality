module

public import PeriodSaitoSubvariation.Comparison

@[expose] public section

/-!
# Every meromorphic disc has simultaneous Deligne frames for both systems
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


variable {b : ℝ} (x : C(punctured b,Schemes.Point S))

theorem common (n : Meromorphic x) :
    ∃ (c' : ℝ) (u' : Frame D c') (v' : Frame E c'),Near x u'.C.U u'.A.toGerm ∧
      Near x v'.C.U v'.A.toGerm ∧ Relates u' v' := by
  obtain ⟨C,G,p⟩ := BoundaryMixed.chart D.image n
  obtain ⟨J,L,r⟩ := BoundaryMixed.chart E.image n
  have d' : BoundaryInvariance.pointOf C G=ᶠ[𝓝[≠] 0] BoundaryInvariance.pointOf J L := by
    filter_upwards [p,r,BoundaryDisc.near (c:=b)] with z hz he' hv
    exact (hz hv).symm.trans (he' hv)
  have j' := (CurveTest.small G.analytic).and (BoundaryRegular.solutions G C.t (C.matrix D.image.F))
  have t' := (CurveTest.small L.analytic).and (BoundaryRegular.solutions L J.t (J.matrix E.image.F))
  obtain ⟨c',⟨y,⟨V'⟩⟩,⟨z',⟨Z⟩⟩,e'⟩ := (j'.and (t'.and (CurveTest.small d'))).exists
  exact ⟨c',⟨C,⟨G,y⟩,V'⟩,⟨J,⟨L,z'⟩,Z⟩,p,r,fun t ht => e' t ht.1 ht.2⟩

include h g w in
theorem disc (n : Meromorphic x) : Transfers (D:=D) (E:=E) f T R x := by
  obtain ⟨c',u',v',q,r,p⟩ := common (D:=D) (E:=E) x n
  obtain ⟨B',s',_⟩ := f.identify u' v' p
  obtain ⟨e',he',⟨U'⟩,⟨Y'⟩⟩ := BoundaryProjection.Map.common u' v'
  let a : Path Complex.I (Complex.I+1) :=
    { toFun := fun t => Complex.I+(t.val:ℂ)
      continuous_toFun := continuous_const.add (Complex.continuous_ofReal.comp continuous_subtype_val)
      source' := by simp
      target' := by simp }
  have ha : upper a := by intro j;change 0<(Complex.I+(j.val:ℂ)).im;simp
  exact transfer f T R h g u' v' s' U' Y' a ha w x q r

def Both := (Into f → BoundaryMixed.Both R E → BoundaryMixed.Both T D) ∧
  (f.Onto → BoundaryMixed.Both T D → BoundaryMixed.Both R E)

include h g w in
theorem both : Both (D:=D) (E:=E) f T R :=
  ⟨fun i q _ y n => (disc f T R h g w y n).1 i (q _ y n),
    fun i q _ y n => (disc f T R h g w y n).2 i (q _ y n)⟩


end SharpPeriods.SaitoSubvariation
