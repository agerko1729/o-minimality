module

public import PeriodCurvePullbacks.Single

@[expose] public section

/-!
# Bounds and rationality for the intrinsic curve filtrations
-/

noncomputable section

namespace SharpPeriods.CurvePullbacks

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

variable (A:Site) {f:Test A}
theorem pull (t:Complete A f) (k:ℤ) :
    W A k=((mixed f).W k).comap (arrow f) ∧ F A k=((mixed f).F k).comap (arrow f) :=
  ⟨t true k,t false k⟩

theorem bounds (k:ℤ) :
    (k<0 → W A k=⊥) ∧ (2≤k → W A k=⊤) ∧ (k≤0 → F A k=⊤) ∧ (2≤k → F A k=⊥) := by
  obtain ⟨Z,h,t⟩ := decisive A
  let g := test A Z h
  have a : (k<0 → (mixed g).W k=⊥) ∧ (2≤k → (mixed g).W k=⊤) ∧
      (k≤0 → (mixed g).F k=⊤) ∧ (2≤k → (mixed g).F k=⊥) :=
    DeligneCurveFlags.one _ _ k
  have b : (⊥:Submodule ℂ _).comap (arrow g)=⊥ := LinearMap.ker_eq_bot.mpr (complete_injective A t)
  rw [(pull A t k).1,(pull A t k).2]
  exact ⟨fun r => by rw [a.1 r,b],fun r => by rw [a.2.1 r,Submodule.comap_top],
    fun r => by rw [a.2.2.1 r,Submodule.comap_top],fun r => by rw [a.2.2.2 r,b]⟩

theorem filtered : Monotone (W A) ∧ Antitone (F A) ∧ ∀k,RationalHodge.Rational (A.L 1) (W A k) := by
  obtain ⟨Z,h,t⟩ := decisive A
  let g := test A Z h
  refine ⟨fun i j p => ?_,fun i j p => ?_,fun k => ?_⟩
  · rw [(pull A t i).1,(pull A t j).1]
    exact Submodule.comap_mono ((mixed g).up p)
  · rw [(pull A t i).2,(pull A t j).2]
    exact Submodule.comap_mono ((mixed g).down p)
  rw [(pull A t k).1]
  exact (g.2.rational 1).pull (A.closed.full 1) (mixed g).full ((mixed g).rational k)


end SharpPeriods.CurvePullbacks
