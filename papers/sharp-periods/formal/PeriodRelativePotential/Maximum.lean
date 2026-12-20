module

public import PeriodRelativePotential.Continuity

@[expose] public section

/-!
# Analytic increments that are absolute coboundaries vanish on a compact variety
-/

noncomputable section

namespace SharpPeriods.RelativePotential

open Set Function Filter CategoryTheory AlgebraicGeometry
open AlgebraicBundleSheet AlgebraicBundleLine Schemes
open PureCup PureDisk Cycles.Chains
open scoped Topology Classical AffineRings Schemes
set_option autoImplicit false
variable {X Y : Space} {R J : Type} [CommRing R] [Algebra ℂ R] [Fintype J]
  (D : Sheet ℂ R J) (a : affine R ⟶ X)
open AlgebraicBundle (Op)
open PureCharts (cm)
open DeligneCech (points)
open PureLocal (pull)
variable (f : Raw (points X) 1)


variable (w : Point X → ℂ)
theorem model (y : Pt R) (u : Primitive D a (delta (X:=points X) w) y) (r : ℂ) :
    PurePotential.Regular (fun x => (r*w (cm a x)).im) y := by
  obtain ⟨k,t,B,p,j⟩ := u
  let F : Domain (Pt R) J := ⟨coords D,local_homeo D⟩
  have := PurePotential.paths (local_homeo D)
  apply PurePotential.Models.regular (A:=F) (g:=fun x => r*k x)
  refine ⟨analyticAt_const.mul t,?_⟩
  filter_upwards [reaches (X:=PureLocal.points R) p (PurePotential.basis y)] with z hz
  obtain ⟨σ,g,h₁,h₂⟩ := hz
  have v := j σ g
  change w (cm a (atV σ 1))-w (cm a (atV σ 0))=k (coords D (atV (X:=PureLocal.points R) σ 1))-k (coords D (atV (X:=PureLocal.points R) σ 0)) at v
  rw [h₁,h₂] at v
  change (r*w (cm a z)).im-(r*w (cm a y)).im=(r*k (coords D z)).im-(r*k (coords D y)).im
  rw [←Complex.sub_im,←Complex.sub_im,←mul_sub,←mul_sub,v]

theorem maximum [Smooth X.hom] [CompactSpace (Point X)] (u : Analytic (delta (X:=points X) w)) :
    delta (X:=points X) w=0 := by
  have q (r : ℂ) : IsLocallyConstant (fun x => (r*w x).im) := by
    apply PurePotential.Regular.constant
    intro x
    obtain ⟨O,y,K,_,B,rfl,t⟩ := sheet _ u x
    exact (model B _ w _ t r).map (u:=fun x => (r*w x).im) (f:=cm (Op.chart O).enter) (cm (Op.chart O).enter).continuous (chart_embedding _).isOpenMap
  funext σ
  have e (r : ℂ) : (r*w (atV σ 1)).im=(r*w (atV σ 0)).im :=
    PureDisk.along σ (fun _ => (IsLocallyConstant.iff_eventually_eq _).mp (q r) _)
  exact sub_eq_zero.mpr (Complex.ext (by simpa using e Complex.I) (by simpa using e 1))

theorem exact_delta {Y : TopCat.{0}} {f : Raw Y 1} (q : Reads f 0) : ∃ p:Y → ℂ,delta p=f := by
  obtain ⟨g,rfl⟩ := (PureCup.exact_iff (n:=0) f).mp q
  refine ⟨fun y => g (ContinuousMap.const _ y),?_⟩
  rw [change_diff]
  congr 1
  ext σ
  exact congrArg g (ContinuousMap.ext (fun x => congrArg σ (Subsingleton.elim _ x)))


end SharpPeriods.RelativePotential
