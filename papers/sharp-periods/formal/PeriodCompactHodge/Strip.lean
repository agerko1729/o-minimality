module

public import PeriodCompactLimits
public import PeriodDeligneProfiles

@[expose] public section

/-!
# Forgetting finite points identifies the first Hodge steps
-/

noncomputable section

namespace SharpPeriods.CompactHodge

open Set Function Filter CategoryTheory AlgebraicGeometry PureCup
open Schemes (Space Point along affine)
open DeligneTerms (Pure)
open DeligneCech (points)
open DeligneRational (dual)
open DeligneMarked (Mark mixed)
open DelignePureAbsolute (absolute)
open RelativePotential (Gives)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable (X : Space) [Pure X] {U : Mark X} (t : U.Finite)


abbrev H := (absolute X 1).F 1
abbrev R := (mixed t 1).F 1
abbrev strip := DelignePairWeights.pull (X:=points X) U 1

theorem hausdorff : T2Space (Point X) := by
  have : IsSeparated X.hom := Pure.separated (X:=X)
  exact DeligneModification.hausdorff X
attribute [local instance] hausdorff

theorem weights : (mixed t 1).W 0=(strip X (U:=U)).ker ∧ (mixed t 1).W 1=⊤ := by
  refine ⟨DeligneProfiles.kernel X t 1,?_⟩
  rw [(DeligneMarked.present t).weights]
  rfl

theorem image : (R X t).map (strip X)=H X :=
  ((DeligneProfiles.maps X t 1).identifies (CompactMotion.onto t) 1).1

def forget : R X t →ₗ[ℂ] H X :=
  (strip X).restrict (fun _ h => (image X t).le ⟨_,h,rfl⟩)

theorem bijective : Bijective (forget X t) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    have c : strip X x.val=0 := congrArg Subtype.val (show forget X t x=0 from hx)
    have w : x.val∈(mixed t 1).W 0 := (weights X t).1.symm ▸ c
    have d := (DeligneExceptional.marked_effective t 1).neutral (mixed t 1) false (show 0<(1:ℤ) from one_pos)
    exact Subtype.ext (d.le ⟨x.prop,w⟩)
  intro y
  obtain ⟨z,h,k⟩ := (image X t).ge y.prop
  exact ⟨⟨z,h⟩,Subtype.ext k⟩

def lift := (LinearEquiv.ofBijective (forget X t) (bijective X t)).symm
theorem absolute_lift (x : H X) : strip X (lift X t x).val=x.val :=
  congrArg Subtype.val ((lift X t).symm_apply_apply x)

end SharpPeriods.CompactHodge
