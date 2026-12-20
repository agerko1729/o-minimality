module

public import PeriodHodgeArcs.Lift
public import PeriodHodgeArcs.Ratios
public import PeriodHodgeArcs.Lines

@[expose] public section

/-!
# The meromorphic arc criterion for a holomorphic projective field
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeArcs

open HodgeCurves RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
  (T : Table t) (γ : ℂ → V n)
open HodgeCoordinates
variable {ι : Type} (p : Pt R → ι → ℂ)

variable [Fintype ι]

def HolomorphicExtension := ∀ x : ℂ → Pt R,Arc x → Projective (p ∘ x)

theorem meromorphic (hp : Nonzero p) : HolomorphicExtension p ↔ HodgeArcs.Extends p := by
  unfold HolomorphicExtension HodgeArcs.Extends
  exact forall_congr' fun x => imp_congr_right fun _ => projective (p ∘ x) (fun z => hp (x z))

theorem atlas (E : AffineRings.Affine R) (L : ∀ x,Nonempty (RationalSections.Local t x)) :
    ∃ D : Atlas T,∀ a b w h i,Arc (fun z => (D a b w h).x z i) := by
  choose D he using fun a b w (h : missing T a b w) => branches T _ (curves T E L a b w h)
  exact ⟨D,he⟩

theorem algebraic [Algebra.Smooth ℂ R] {d : Fin n → Derivation ℂ R R}
    (ht : Variation.Coordinates t d) (E : AffineRings.Affine R) (h : Holomorphic p t) (hp : Nonzero p) :
    (Regular p ↔ HolomorphicExtension p) ∧ (Defined p E ↔ HolomorphicExtension p) := by
  have := Algebra.FiniteType.isNoetherianRing ℂ R
  have L (x) : Nonempty (RationalSections.Local t x) := ⟨(h x).some.u⟩
  obtain ⟨B⟩ := table t (SpecializationModules.etale ht)
  obtain ⟨D,hD⟩ := atlas B E L
  have e : HolomorphicExtension p → HodgeCurves.Extends p B := fun u => (tests p B D).mpr
    fun a b w hw i j k => (meromorphic p hp).mp u _ (hD a b w hw k) i j
  have k := HodgeCurves.criterion p ht E h hp B
  have v : Regular p ↔ HolomorphicExtension p :=
    ⟨fun h => (meromorphic p hp).mpr (regular_extends p h hp),fun h => k.1.mpr (e h)⟩
  exact ⟨v,k.2.trans (k.1.symm.trans v)⟩

end SharpPeriods.HodgeArcs
