module

public import PeriodSaitoExact.Comparison
public import PeriodSaitoExact.Sub
public import PeriodSaitoExact.Factor

@[expose] public section

/-!
# Exactness of the rational mixed Hodge limit for arbitrary original weight indices
-/

noncomputable section

namespace SharpPeriods.SaitoExact

open Set Function Module DeligneGeometry
open KashiwaraGlue (Flag Relative Bounded)
open KashiwaraNumbers (dim)
open MonodromyDegree (Inherits)
open FiltrationDegree (rank weight reverse degree Ends mono equality bounded)
open MixedSubobjects (ofMixed)
open RationalHodge (Rational fractions)
open scoped Classical
set_option autoImplicit false
variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
variable {L : Set V} {K : Set E} (f : V →ₗ[ℂ] E)


structure Result (S : Data L) (T : Data K) : Prop where
  joint : ∀ Z Y,Limit S Z → Limit T Y → Comparison f S T Z Y
  sub : Injective f → ∀ Y,Limit T Y →
    ∃! Z,Limit S Z ∧ Comparison f S T Z Y ∧ Z.W=pull f Y.W ∧ S.F=pull f T.F ∧ S.W=pull f T.W
  factor : Surjective f → ∀ Z,Limit S Z →
    ∃! Y,Limit T Y ∧ Comparison f S T Z Y ∧ Y.W=push f Z.W ∧ T.F=push f S.F ∧ T.W=push f S.W

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
theorem result {S : Data L} {T : Data K} (h : Maps f S T) : Result f S T := by
  refine ⟨fun _ _ => comparison h,fun e Y y => ?_,fun e Z z => ?_⟩
  · obtain ⟨Z,z,_,q⟩ := embed h e y
    obtain ⟨_,w,t⟩ := sub h e y
    rw [y.hodge] at t
    exact ⟨Z,⟨z,comparison h z y,q,t.symm,w.symm⟩,fun _ v => unique v.1 z⟩
  obtain ⟨Y,y,_,q⟩ := project h e z
  obtain ⟨_,w,t⟩ := image h e z
  rw [z.hodge] at t
  exact ⟨Y,⟨y,comparison h z y,q,t.symm,w.symm⟩,fun _ v => unique v.1 y⟩

def Claims : Prop := ∀ {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] {L : Set V} {K : Set E}
    (f : V →ₗ[ℂ] E) (S : Data L) (T : Data K),Maps f S T → Result f S T

theorem verified : Claims := fun f _ _ => result f


end SharpPeriods.SaitoExact
