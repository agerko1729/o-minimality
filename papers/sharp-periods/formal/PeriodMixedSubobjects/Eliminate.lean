module

public import PeriodMixedSubobjects.Natural

@[expose] public section

/-!
# Removing a single Hodge component at the highest weight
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


namespace System
variable (H : System V) (s : Bool) (p : ℤ)

def remove (k : ℤ) := LinearMap.id-(H.project s p).comp ((H.project (!s) (k-p)).comp (H.project s p))
theorem acts (k : ℤ) (v : V) :
    H.remove s p k v=v-H.project s p (H.project (!s) (k-p) (H.project s p v)) := rfl

theorem stable {A : Submodule ℂ V} (a : H.Sub A) (k : ℤ) : MapsTo (H.remove s p k) A A :=
  fun _ h => A.sub_mem h (a.keeps _ _ (a.keeps _ _ (a.keeps _ _ h)))

theorem lower (k : ℤ) {x : V} (t : x∈H.M (k-1)) : H.remove s p k x=x := by
  have u : H.project s p x∈H.other (!s) (k-p) (k-1) := by
    rw [other,Bool.not_not,show k-1+1-(k-p)=p by omega]
    exact ⟨H.projected _ _ _,H.weight _ _ t⟩
  rw [acts,H.zero _ _ (le_iSup (H.other (!s) (k-p)) (k-1) u),map_zero,sub_zero]

theorem raise (k : ℤ) {x : V} (t : x∈H.M k) (u : x∈H.F s p ⊔ H.M (k-1)) :
    H.remove s p k x∈H.F s (p+1) ⊔ H.M (k-1) := by
  let Q := H.project s p
  let P := H.project (!s) (k-p)
  let v := Q x
  let A := H.F s (p+1) ⊔ H.M (k-1)
  have q : v∈H.M k := H.weight s p t
  have b : v-P v∈H.upto (!s) (k-p) k := (H.keep _ _ H.top k ⟨trivial,q⟩).2.2
  rw [H.advance,other,Bool.not_not,show k+1-(k-p)=p+1 by omega] at b
  obtain ⟨y,hy,z,hz,w⟩ := Submodule.mem_sup.mp b
  have a : Q (v-P v)∈A := by
    rw [← w,map_add,show Q y=y from H.fixed _ _ (H.X.down _ (by omega) hy.1)]
    exact Submodule.add_mem_sup hy.1 (H.weight _ _ (H.within _ _ _ hz))
  change x-Q (P v)∈A
  have j : Q v=v := H.fixed _ _ (H.projected _ _ _)
  rw [map_sub,j] at a
  simpa using A.add_mem (show x-v∈A from Submodule.mem_sup_right (H.same s p u)) a

def iterate (k : ℤ) : ℕ → End ℂ V
  | 0 => LinearMap.id
  | i+1 => (H.remove s (p+i) k).comp (iterate k i)

theorem stays {A : Submodule ℂ V} (a : H.Sub A) (k : ℤ) (j : ℕ) : MapsTo (H.iterate s p k j) A A := by
  induction j with
  | zero => exact fun _ x => x
  | succ j t => exact fun _ x => H.stable s _ a k (t x)

theorem fixed_below (k : ℤ) (j : ℕ) {v : V} (t : v∈H.M (k-1)) : H.iterate s p k j v=v := by
  induction j with
  | zero => rfl
  | succ j a => rw [iterate,LinearMap.comp_apply,a,H.lower _ _ _ t]

theorem step (k : ℤ) (j : ℕ) {v : V} (u : v∈H.M k) (f : v∈H.F s p) :
    H.iterate s p k j v∈H.F s (p+j) ⊔ H.M (k-1) := by
  induction j with
  | zero => simpa [iterate] using (Submodule.mem_sup_left f : v∈H.F s p⊔H.M (k-1))
  | succ j a =>
    rw [iterate,LinearMap.comp_apply,Nat.cast_succ,← add_assoc]
    exact H.raise _ _ k (H.stays _ _ (H.weight_sub k) _ _ u) a
end System


end SharpPeriods.MixedSubobjects
