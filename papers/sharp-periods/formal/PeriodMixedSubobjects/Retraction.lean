module

public import PeriodMixedSubobjects.Eliminate

@[expose] public section

/-!
# Weight retractions preserving every subobject and every lower-weight image
-/

noncomputable section

namespace SharpPeriods.MixedSubobjects

open Set Function Module
open Deligne (Flags)
open DeligneGeometry (Opposed)
open KashiwaraGlue (Bounded Flag)
open scoped Classical
set_option autoImplicit false

variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]



namespace Maps
variable {H : System V} {J : System E} {f : V →ₗ[ℂ] E} {t : ℤ} (h : Maps H J f t)
include h

theorem remove (s : Bool) (p k : ℤ) (v : V) :
    f (H.remove s p k v)=J.remove s (p-t) (k-2*t) (f v) := by
  rw [System.acts,System.acts,map_sub,h.natural,h.natural,h.natural,show k-p-t=k-2*t-(p-t) by omega]

theorem iterate (s : Bool) (p k : ℤ) (n : ℕ) (v : V) :
    f (H.iterate s p k n v)=J.iterate s (p-t) (k-2*t) n (f v) := by
  induction n with
  | zero => rfl
  | succ j a =>
    rw [System.iterate,System.iterate,LinearMap.comp_apply,LinearMap.comp_apply,h.remove,a,
      show p+j-t=p-t+j by omega]
end Maps

namespace System
variable (H : System V)
structure Good (k : ℤ) (a : End ℂ V) : Prop where
  fixed : ∀ v∈H.M k,a v=v
  stable : ∀ A,H.Sub A → MapsTo a A A
  image : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] {J : System E} {f : V →ₗ[ℂ] E} {t : ℤ},
    Maps H J f t → ∀ x,f x∈J.M (k-2*t) → f (a x)=f x

theorem shrink (u : H.X.Finite) (k : ℤ) :
    ∃ a,H.Good (k-1) a ∧ MapsTo a (H.M k) (H.M (k-1)) := by
  obtain ⟨⟨p,w⟩,⟨q,v⟩⟩ := u false
  let j := (q-p).toNat
  have t : H.F false (p+j)=⊥ := bot_unique ((H.X.down _ (by unfold j;omega : q≤p+j)).trans_eq v)
  refine ⟨H.iterate false p k j,⟨fun _ z => H.fixed_below _ _ _ _ z,fun _ y => H.stays _ _ y _ _,?_⟩,?_⟩
  · intro E _ _ J f b h x hx
    rw [h.iterate]
    exact J.fixed_below _ _ _ _ (by rwa [show k-2*b-1=k-1-2*b by omega])
  intro x hx
  have a := H.step false p k j hx (show x∈H.X.flag false p by rw [w];trivial)
  rwa [t,bot_sup_eq] at a

theorem retraction (u : H.X.Finite) (k : ℤ) : ∃ a,H.Good k a ∧ ∀ v,a v∈H.M k := by
  obtain ⟨b,hb⟩ := H.bounded.last
  have z (i) (t : b ≤ i) : ∃ a,H.Good i a ∧ ∀ v,a v∈H.M i := by
    refine ⟨LinearMap.id,⟨fun _ _ => rfl,fun _ _ _ h => h,fun _ _ _ => rfl⟩,?_⟩
    rw [top_unique (hb.ge.trans (H.bounded.mono t))]
    exact fun _ => trivial
  induction k using Int.inductionOn' (b := b) with
  | zero => exact z _ le_rfl
  | succ _ t _ => exact z _ (by omega)
  | pred i _ ih =>
    obtain ⟨a,g,e⟩ := ih
    obtain ⟨d,j,t⟩ := H.shrink u i
    refine ⟨d.comp a,⟨?_,fun A v _ p => j.stable A v (g.stable A v p),?_⟩,fun x => t (e x)⟩
    · intro x w
      rw [LinearMap.comp_apply,g.fixed x (H.bounded.mono (by omega) w),j.fixed x w]
    intro E _ _ J f b h x hx
    have q := g.image h x (J.bounded.mono (by omega) hx)
    rw [LinearMap.comp_apply,j.image h (a x) (by rwa [q]),q]
end System


end SharpPeriods.MixedSubobjects
