module

public import PeriodMixedEquivalence.Unit

@[expose] public section

/-!
# The unit, counit and both functors preserve the specified perverse comparison
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedEquivalence

open GeometricPeriods PerversePeriods PerverseMorphisms
open RelativeBetti.Coefficients (higher)
variable {S : Schemes.Space} [Smooth S.hom] {d : ℤ} {l : ℕ} {k : ℕ → ℤ}
variable {X Y Z : Bundle S d l k} {R T V : Betti S d l k}

/-- Strictness on sections over every affine open and on every scheme
stalk, in addition to the rational perverse and de Rham comparisons. -/
def Matches (f : X ⟶ Y) (g : higher X.P ⟶ higher Y.P) :=
  Mixed f.val g X.F Y.F ∧ MixedStalks.Filtered f.val X.F Y.F

theorem match_iff (f : X ⟶ Y) (g : higher X.P ⟶ higher Y.P) :
    Matches f g ↔ (descent f).val = g := by
  constructor
  · exact fun h => (correspondence f).unique (descent_spec f) h.1
  intro e
  have h := descent_spec f
  rw [e] at h
  exact ⟨h,MixedStalks.mixed h⟩

theorem strict (g : R ⟶ T) (f : realize R ⟶ realize T) : Matches f g.val ↔ f = lift g := by
  refine (match_iff f _).trans ?_
  exact ⟨fun h => faithful.map_injective (Subtype.ext (h.trans (value g).symm)),
    fun e => by rw [e]; exact value g⟩

theorem unique_comparison (X : Bundle S d l k) (u : X ≅ realize (read X)) :
    Matches u.hom (𝟙 (higher X.P)) ↔ u = compare X := by
  refine (match_iff u.hom _).trans ?_
  have h : (descent (compare X).hom).val = 𝟙 (higher X.P) := congrArg Subtype.val (compare_value X)
  exact ⟨fun e => Iso.ext (faithful.map_injective (Subtype.ext (e.trans h.symm))),fun e => e ▸ h⟩

end SharpPeriods.MixedEquivalence
