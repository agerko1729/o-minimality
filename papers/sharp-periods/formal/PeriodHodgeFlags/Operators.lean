module

public import PeriodHodgeFlags.Transverse

@[expose] public section

/-!
# Hodge filtrations compatible with the order filtration on differential operators
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeFlags

open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison PerversePeriods
open HodgeWeights (Flag Realizes)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ}
    (A : Realization P d) (G : ℤ → Flag P)

structure Variation : Prop where
  decreasing : ∀ p,G (p+1) ≤ G p
  step : ∀ p,Step A.image (G p)
  transverse : ∀ p,Transverse A.image (G (p+1)) (G p)

structure Filtered (Y : ℤ → Part A.M) : Prop where
  realizes : ∀ p,HodgeWeights.Realizes A.image (G p) (Y p)
  decreasing : ∀ p,Y (p+1) ≤ Y p
  respects : Respects A.L Y

theorem variation : Variation A G ↔ ∃ Y,Filtered A G Y := by
  constructor
  · intro h
    let Y : ℤ → Part A.M := fun p => part A.image _ (h.step p)
    have e (p) : HodgeWeights.Realizes A.image (G p) (Y p) := realizes A.image _ (h.step p)
    have hd (p) : Y (p+1) ≤ Y p := (HodgeWeights.inclusions _ _ (e _) (e _)).mpr (h.decreasing p)
    exact ⟨Y,e,hd,FilteredAction.respects A.L _ hd
      (fun p => lowers A.image _ _ _ _ (h.transverse p) (e _) (e _))⟩
  rintro ⟨Y,hy⟩
  have hd (p) : G (p+1) ≤ G p := (HodgeWeights.inclusions _ _ (hy.realizes _) (hy.realizes _)).mp (hy.decreasing p)
  exact ⟨hd,fun p => (criterion _ _).mpr ⟨Y p,hy.realizes p⟩,
    fun p => transverse A.image _ _ _ _ (hy.realizes _) (hy.realizes _) (hd p)
      (Respects.griffiths _ hy.respects p)⟩

end SharpPeriods.HodgeFlags
