module

public import PeriodSchemes.Pull

@[expose] public section

/-!
# Closed relative pairs commute with base change
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open CategoryTheory.Limits

variable {X Y S T : Space} (p : X ⟶ S) (u : T ⟶ S) (f : Y ⟶ X)

def pullMap : pull (f ≫ p) u ⟶ pull p u :=
  join p u (pr₁ (f ≫ p) u ≫ f) (pr₂ (f ≫ p) u) ((Category.assoc _ _ _).trans (square _ _))

theorem pullMap_fst : pullMap p u f ≫ pr₁ p u = pr₁ (f ≫ p) u ≫ f :=
  join_fst _ _ _ _ _

theorem pullMap_snd : pullMap p u f ≫ pr₂ p u = pr₂ (f ≫ p) u :=
  join_snd _ _ _ _ _

theorem pullback_map :
    IsPullback (pr₁ (f ≫ p) u).left (pullMap p u f).left f.left (pr₁ p u).left := by
  have h : IsPullback (pr₁ (f ≫ p) u).left ((pullMap p u f).left ≫ (pr₂ p u).left)
      (f.left ≫ p.left) u.left := by
    change IsPullback _ (pullMap p u f ≫ pr₂ p u).left (f ≫ p).left u.left
    rw [pullMap_snd]
    exact IsPullback.of_hasPullback _ _
  exact h.of_bot (congrArg Over.Hom.left (pullMap_fst p u f).symm) (IsPullback.of_hasPullback _ _)

instance [IsClosedImmersion f.left] : IsClosedImmersion (pullMap p u f).left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion) (pullback_map p u f) inferInstance

theorem pull_mem (z : Point (pull p u)) :
    z ∈ range (along (pullMap p u f)) ↔ along (pr₁ p u) z ∈ range (along f) := by
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨along (pr₁ (f ≫ p) u) y,?_⟩
    unfold along
    rw [Category.assoc,Category.assoc,pullMap_fst]
  rintro ⟨y,hy⟩
  have he : y ≫ f ≫ p = (z ≫ pr₂ p u) ≫ u := by
    rw [← Category.assoc,show y ≫ f = z ≫ pr₁ p u from hy]
    exact square_apply p u z
  let w := join (f ≫ p) u y (z ≫ pr₂ p u) he
  refine ⟨w,pull_ext p u ?_ ?_⟩
  · unfold along
    rw [Category.assoc,pullMap_fst,← Category.assoc,show w ≫ pr₁ _ _ = y from join_fst _ _ _ _ _]
    exact hy
  unfold along
  rw [Category.assoc,pullMap_snd]
  exact join_snd _ _ _ _ _
end SharpPeriods.Schemes
