module

public import PeriodCurveWeights.Curve

@[expose] public section

/-!
# Every rational subspace of the lowest grade of a curve is mixed
-/

noncomputable section

namespace SharpPeriods.CurveWeights

open Set Function CategoryTheory AlgebraicGeometry Schemes
open TopologicalSpace (Closeds)
open DeligneClosedSupports (source inclusion support)
open DeligneCurveDimension (Small)
open DeligneDimensionOne (degree)
open scoped Schemes Classical Topology
set_option autoImplicit false
open CurveComparisons (Site curve Agrees Sends)
open DeligneClosedSupports (complex)
open MixedSubobjects (ofMixed)
open CurveClosures (Narrow)
open CurveDetection (sub map)
open DeligneGeometry (Mixed)
open CurvePullbacks (Test step flag W F defect maximal arrow mixed)
open DeligneClosedSupports (Algebraic)

open FiltrationDegree (rank weight reverse)
open KashiwaraNumbers (dim)
variable {A:Site} (f:Test A) (U:Submodule ℂ (f.1.val.H 1))

theorem low (s:U≤(mixed f).W 0) (v:RationalHodge.Rational (f.1.val.L 1) U) :
    (ofMixed (mixed f)).Sub U := by
  let M := mixed f
  have b (k:ℤ) : (k<0 → M.W k=⊥) ∧ (2≤k → M.W k=⊤) ∧ (k≤0 → M.F k=⊤) ∧ (2≤k → M.F k=⊥) :=
    DeligneCurveFlags.one _ _ k
  have w (k:ℤ) (h:k<0) : rank M.W U k=0 := by rw [rank,(b k).1 h,inf_bot_eq];simp [dim]
  have t (k:ℤ) (h:0≤k) : rank M.W U k=dim U := by rw [rank,inf_eq_left.mpr (s.trans (M.up h))]
  have e : weight M.W U=0 := by
    rw [weight,CurvePullbacks.two _ (fun k h => w k (by omega)) (fun k h => (t k h).trans (t 0 le_rfl).symm),
      w (-1) (by decide),neg_zero]
  have j : weight (reverse M.F) U≤0 := by
    rw [weight,CurvePullbacks.two _ (by
      intro k h; rw [rank,reverse,(b _).2.2.2 (by omega),inf_bot_eq];simp [dim])
      (by intro k h;rw [rank,rank,reverse,reverse,(b _).2.2.1 (by omega),(b _).2.2.1 (by omega)])]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)
  obtain ⟨p,a⟩ := FiltrationDegree.verified.rational M U v
  apply a.mpr
  omega


end SharpPeriods.CurveWeights
