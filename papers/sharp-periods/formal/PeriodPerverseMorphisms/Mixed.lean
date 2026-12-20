module

public import PeriodPerverseMorphisms.Flags

@[expose] public section

/-!
# Full faithfulness for rational mixed Hodge comparisons and strictness on all fibers
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.PerverseMorphisms

open GeometricPeriods AlgebraicBundle HodgeComparison HodgeBundles AnalyticComparison PerversePeriods
attribute [local instance] HasDerivedCategory.standard
variable {S : Schemes.Space} [Smooth S.hom] {P Q R : Pair S} {d : ℤ}
  (A : Realization P d) (B : Realization Q d)

open TopologicalSpace Opposite RelativeBetti.Coefficients
local notation "T" => RelativeBetti.Image.space S
local notation "R₀" => RelativeBetti.Rational.forget T
variable {U : Opens (Schemes.Point S)} {x : Schemes.Point S} (hx : x ∈ U)
variable (f : arrow A B) (g : higher P ⟶ higher Q)
variable {l : ℕ} {k : ℕ → ℤ}

variable {A B} (H : Flags A l k) (J : Flags B l k)

structure Mixed : Prop where
  commutes : Compares A B f (qMap P Q d g)
  stalks : Agrees A B f g
  linear : AlgebraicBundleAction.Linear B.L A.L f.val
  steps : Algebraic f H J
  induced : ∀ i p, Into A B f (H.system.induced i p) (J.system.induced i p)
  strict : ∀ x, MixedStrictness.Strict H.system J.system x x (response g x)
  strictGrade : ∀ x i p, (H.fiber x i p).map (response g x) = J.fiber x i p ⊓ (response g x).range
  sections : ∀ {O : S.left.Opens} (s : Γ(A.M,O)) x,
    response g x (A.image.identify.sectionClass s x) = B.image.identify.sectionClass (Map.app f.val O s) x

theorem mixed (c : Compares A B f (qMap P Q d g)) (h : Preserves g H J) : Mixed f g H J := by
  have v := filtered f g H J c h
  have e (x : Schemes.Point S) (i : Fin l) (p : ℤ) :
      (H.fiber x i p).map (response g x) = J.fiber x i p ⊓ (response g x).range := by
    rw [indices,indices]
    exact level_map (MixedStrictness.morphism (v x)) i.isLt
  refine ⟨c,(stalk_iff _ _ _ _).mp ((links _ _ _ _).mp c),linear A B f,
    (algebraic_iff _ _ _ _ c).mpr h,?_,fun x => MixedStrictness.strict (v x),e,?_⟩
  · intro i p
    refine (induced A B f g _ _ c).mpr fun x a ha => ?_
    exact ((e x i p).le (show response g x a ∈ (H.fiber x i p).map (response g x) from ⟨a,ha,rfl⟩)).1
  intro O s x
  rw [← responds A B f g x c]
  exact on_section A B f s x

theorem filtered_lift : (∃! f, Mixed f g H J) ↔ Preserves g H J := by
  constructor
  · rintro ⟨f,h,_⟩
    exact (algebraic_iff _ _ _ _ h.commutes).mp h.steps
  intro h
  obtain ⟨f,c,u⟩ := comparison A B (qMap P Q d g)
  exact ⟨f,mixed f g H J c h,fun _ w => u _ w.commutes⟩

theorem filtered_descend : (∃! g, Mixed f g H J) ↔ OverQ A B f ∧ Algebraic f H J := by
  constructor
  · rintro ⟨g,h,_⟩
    exact ⟨rational_of _ _ _ h.commutes,h.steps⟩
  rintro ⟨a,h⟩
  obtain ⟨g,c,u⟩ := splits A B f a
  have t := (links _ _ _ _).mpr c
  exact ⟨g,mixed f g H J t ((algebraic_iff _ _ _ _ t).mp h),fun _ w => u _ ((links _ _ _ _).mp w.commutes)⟩

end SharpPeriods.PerverseMorphisms
