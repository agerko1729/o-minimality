module

public import PeriodKashiwaraWeights.Hodge
public import PeriodKashiwaraBetti.Tate

@[expose] public section

/-!
# Substructures for the two open extensions and their common image
-/

noncomputable section

namespace SharpPeriods.KashiwaraWeights

open Set Function Module
open scoped Classical
set_option autoImplicit false

open KashiwaraGlue (Flag Bounded Relative glue)
open MixedSubobjects (System Maps)
open KashiwaraGlue (Data Support)
variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    {H : System V} {J : System E} {f : V →ₗ[ℂ] E} {g : E →ₗ[ℂ] V} {W : Flag ℂ V}



open MixedSubobjects (ofMixed finite)
open KashiwaraBetti (twist)
open KashiwaraGlue (openStar openShriek)
variable {L : Set V} {Z : DeligneGeometry.Mixed L} {N : End ℂ V}

structure Nearby (Z : DeligneGeometry.Mixed L) (W : Flag ℂ V) (N : End ℂ V) : Prop where
  relative : Relative N W Z.W
  log : Z.Maps (twist Z 1) N
  steps : ∀ k,(ofMixed Z).Sub (W k)

namespace Nearby
variable (h : Nearby Z W N)
include h
theorem operate : Maps (ofMixed Z) (ofMixed Z) N 1 :=
  ⟨h.log.weight,h.log.flags⟩

theorem star : HodgeData (ofMixed Z) (ofMixed (twist Z 1)) N LinearMap.id W :=
  ⟨h.relative,MixedSubobjects.mixed h.log,⟨fun _ _ u => u,fun _ _ _ u => u⟩,
    h.steps,finite Z,finite (twist Z 1)⟩

theorem shriek : HodgeData (ofMixed Z) (ofMixed Z) LinearMap.id N W := by
  refine ⟨h.relative,?_,h.operate,h.steps,finite Z,finite Z⟩
  refine ⟨fun k => ?_,fun s p => ?_⟩
  · rw [mul_zero,sub_zero];exact fun _ u => u
  rw [sub_zero];exact fun _ u => u

theorem sub (k : ℤ) : (ofMixed Z).Sub (openStar N W Z.W k) := by
  rw [h.relative.open_formula,KashiwaraGlue.star]
  exact (h.operate.map (h.steps _)).sup (((ofMixed Z).weight_sub _).inf (h.steps _))

theorem strict (k : ℤ) : (openShriek N W Z.W k).map N=openStar N W Z.W k⊓N.range := by
  apply h.relative.strict
  obtain ⟨i,t⟩ := h.relative.weights.last
  have a := h.operate.filtered (finite Z) (h.steps i) k
  rw [t] at a
  simpa only [inf_top_eq,mul_one,Submodule.map_top,ofMixed] using a

theorem joint (k i : ℤ) (s : Bool) (p : ℤ) :
    (Z.flags.flag s p ⊓ (Z.W i ⊓ openShriek N W Z.W k)).map N =
      Z.flags.flag s (p-1) ⊓ (Z.W (i-2) ⊓ (openStar N W Z.W k ⊓ N.range)) := by
  rw [← h.strict]
  exact h.operate.joint (finite Z) (h.shriek.sub k) i s p
end Nearby


end SharpPeriods.KashiwaraWeights
