module

public import PeriodHodgeFlags.Operators

@[expose] public section

/-!
# Independence of the criteria from the chosen regular realization
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeFlags

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison PerversePeriods
open HodgeWeights (Flag Realizes)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ}
    (A : Realization P d) (G : ℤ → Flag P)

variable (B : Realization P d) (W : Flag P)

theorem transfer (h : Step A.image W) : Step B.image W := by
  obtain ⟨X,hX⟩ := (criterion _ _).mp h
  obtain ⟨e,he,_⟩ := A.unique B
  have hm := (A.matches_iff B e).mp he
  refine (criterion _ _).mpr ⟨MixedComparison.move e X,fun x => ?_⟩
  exact (MixedComparison.same_space hm X x).trans (hX x)

theorem equivalent : Step A.image W ↔ Step B.image W :=
  ⟨transfer A B W,transfer B A W⟩

theorem move (h : Variation A G) : Variation B G := by
  obtain ⟨X,hX⟩ := (variation A G).mp h
  obtain ⟨e,he,_⟩ := A.unique B
  have hm := (A.matches_iff B e).mp he
  let Y := fun p => MixedComparison.move e (X p)
  have hy (p) : Y (p+1) ≤ Y p := MixedComparison.ordered e _ _ (hX.decreasing p)
  refine (variation B G).mpr ⟨Y,?_,hy,FilteredAction.respects B.L _ hy ?_⟩
  · exact fun p x => (MixedComparison.same_space hm _ x).trans (hX.realizes p x)
  exact fun p => MixedComparison.lowers e _ _ hm.2.1 (Respects.griffiths _ hX.respects p)

theorem independent : Variation A G ↔ Variation B G :=
  ⟨move A G B,move B G A⟩

end SharpPeriods.HodgeFlags
