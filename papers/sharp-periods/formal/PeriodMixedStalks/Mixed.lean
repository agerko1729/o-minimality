module

public import PeriodMixedStalks.Result

@[expose] public section

/-!
# Affine and sheaf strictness for rational perverse morphisms respecting mixed Hodge flags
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

structure Filtered (f : arrow A B) (H : Flags A l k) (J : Flags B l k) : Prop where
  weight : ∀ i, Result f.val (H.steps.W i) (H.steps.W i) (J.steps.W i) (J.steps.W i)
  hodge : ∀ p, Result f.val (H.steps.G p) (H.steps.G p) (J.steps.G p) (J.steps.G p)
  joint : ∀ p i, Result f.val (H.steps.G p) (H.steps.W i) (J.steps.G p) (J.steps.W i)
  induced : ∀ i p, Result f.val (H.system.induced i p) (H.system.induced i p)
    (J.system.induced i p) (J.system.induced i p)

theorem mixed (h : Mixed f g H J) : Filtered f H J := by
  have t := comparison h
  exact ⟨fun i => result f.val _ _ _ _ f.prop (t.weight i) (h.steps.1 i) (h.steps.1 i),
    fun p => result f.val _ _ _ _ f.prop (t.hodge p) (h.steps.2 p) (h.steps.2 p),
    fun p i => result f.val _ _ _ _ f.prop (t.joint p i) (h.steps.2 p) (h.steps.1 i),
    fun i p => result f.val _ _ _ _ f.prop (t.induced i p) (h.induced i p) (h.induced i p)⟩

theorem existence : (∃! f, Mixed f g H J ∧ Filtered f H J) ↔ PerverseMorphisms.Preserves g H J := by
  constructor
  · rintro ⟨f,⟨e,_⟩,_⟩
    exact (PerverseMorphisms.algebraic_iff _ _ _ _ e.commutes).mp e.steps
  intro hp
  obtain ⟨f,h,t⟩ := (PerverseMorphisms.filtered_lift _ _ _).mpr hp
  exact ⟨f,⟨h,mixed h⟩,fun y hy => t y hy.1⟩

theorem descent : (∃! g, Mixed f g H J ∧ Filtered f H J) ↔
    PerverseMorphisms.OverQ A B f ∧ PerverseMorphisms.Algebraic f H J := by
  constructor
  · rintro ⟨g,⟨e,_⟩,_⟩
    exact ⟨PerverseMorphisms.rational_of _ _ _ e.commutes,e.steps⟩
  intro hp
  obtain ⟨g,h,t⟩ := (PerverseMorphisms.filtered_descend _ _ _).mpr hp
  exact ⟨g,⟨h,mixed h⟩,fun y hy => t y hy.1⟩

end SharpPeriods.MixedStalks
