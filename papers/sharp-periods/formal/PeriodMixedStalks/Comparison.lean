module

public import PeriodMixedStalks.Realizations

@[expose] public section

/-!
# Strictness for the two filtrations, their intersections and the induced steps
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle GeometricPeriods HodgeBundles PerversePeriods
open PerverseMorphisms (arrow Flags response Mixed)
open RelativeBetti.Coefficients (higher)
variable {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {d : ℤ}
  {A : Realization P d} {B : Realization Q d} {l : ℕ} {k : ℕ → ℤ}
  {H : Flags A l k} {J : Flags B l k} {f : arrow A B} {g : higher P ⟶ higher Q}

structure Comparison (f : arrow A B) (H : Flags A l k) (J : Flags B l k) : Prop where
  weight : ∀ i, Strict f.val (H.steps.W i) (H.steps.W i) (J.steps.W i) (J.steps.W i)
  hodge : ∀ p, Strict f.val (H.steps.G p) (H.steps.G p) (J.steps.G p) (J.steps.G p)
  joint : ∀ p i, Strict f.val (H.steps.G p) (H.steps.W i) (J.steps.G p) (J.steps.W i)
  induced : ∀ i p, Strict f.val (H.system.induced i p) (H.system.induced i p)
    (J.system.induced i p) (J.system.induced i p)

theorem comparison (h : Mixed f g H J) : Comparison f H J where
  weight i := one h _ _ (h.steps.1 i) fun x => (h.strict x).weight i
  hodge p := one h _ _ (h.steps.2 p) fun x => (h.strict x).hodge p
  joint p i := filtered h _ _ _ _ (h.steps.2 p) (h.steps.1 i)
    (fun x => joint A.image x _ _ (MixedStrictness.lift_all A.image H.steps H.graded x p i))
    (fun x => (h.strict x).joint p i)
  induced i p := one h _ _ (h.induced i p) fun x => h.strictGrade x i p

/-- A rational perverse morphism lifts uniquely to a strict filtered
morphism if and only if it respects the two Betti filtrations. -/
theorem lift : (∃! f, Mixed f g H J ∧ Comparison f H J) ↔ PerverseMorphisms.Preserves g H J := by
  constructor
  · rintro ⟨h,⟨e,_⟩,_⟩
    exact (PerverseMorphisms.algebraic_iff _ _ _ _ e.commutes).mp e.steps
  intro hp
  obtain ⟨f,h,t⟩ := (PerverseMorphisms.filtered_lift _ _ _).mpr hp
  exact ⟨f,⟨h,comparison h⟩,fun y hy => t y hy.1⟩

end SharpPeriods.MixedStalks
