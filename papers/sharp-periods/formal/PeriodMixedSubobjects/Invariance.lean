module

public import PeriodMixedSubobjects.Projection

@[expose] public section

/-!
# A subspace is mixed precisely when both families of canonical projections preserve it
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

def Stable (A : Submodule ℂ V) := ∀ s p,MapsTo (H.project s p) A A

theorem sub_iff (A : Submodule ℂ V) : H.Sub A ↔ H.Stable A := by
  constructor
  · intro t s p v w
    obtain ⟨k,hk⟩ := H.bounded.last
    exact (H.keep s p t k ⟨w,by rw [hk];trivial⟩).1.1
  intro a k
  constructor
  · rintro s p v ⟨hv,t⟩
    let x := H.project s p v
    have u := H.keep s p H.top k ⟨Submodule.mem_top,t⟩
    let y := v-x
    have d : y∈A := A.sub_mem hv (a _ _ hv)
    have e : y∈H.M k := H.within s p k u.2.2
    have b : y∈H.F (!s) (k+1-p)⊔H.M (k-1) := by
      have r : y∈H.upto s p k := u.2.2
      rw [H.advance] at r
      exact (show H.other s p k ⊔ H.upto s p (k-1)≤_ from
        sup_le_sup inf_le_left (H.within s p (k-1))) r
    let z := H.project (!s) (k+1-p) y
    refine Submodule.mem_sup.mpr ⟨x+z,Submodule.add_mem_sup ?_ ?_,y-z,?_,by unfold y;abel⟩
    · exact ⟨H.projected _ _ v,a _ _ hv,u.1.2⟩
    · exact ⟨H.projected _ _ y,a _ _ d,H.weight _ _ e⟩
    exact ⟨A.sub_mem d (a _ _ d),H.same _ _ b⟩
  intro s p x hx y hy t
  exact ⟨hx.2.1,(H.grade k).disjoint s p x ⟨hx.1,hx.2.2⟩ y ⟨hy.1,hy.2.2⟩ t.2⟩

theorem weight_sub (k : ℤ) : H.Sub (H.M k) :=
  (H.sub_iff _).mpr (fun s p _ h => H.weight s p h)

theorem bot : H.Sub ⊥ := by
  obtain ⟨k,h⟩ := H.bounded.first
  rw [← h]
  exact H.weight_sub k

variable {H} {A B : Submodule ℂ V}
theorem Sub.keeps (a : H.Sub A) : H.Stable A := (H.sub_iff _).mp a

theorem Sub.inf (a : H.Sub A) (b : H.Sub B) : H.Sub (A⊓B) :=
  (H.sub_iff _).mpr (fun _ _ _ t => ⟨a.keeps _ _ t.1,b.keeps _ _ t.2⟩)

theorem Sub.sup (a : H.Sub A) (b : H.Sub B) : H.Sub (A⊔B) := by
  refine (H.sub_iff _).mpr fun s p v hv => ?_
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.add_mem_sup (a.keeps _ _ hx) (b.keeps _ _ hy)

theorem Sub.distrib (a : H.Sub A) (b : H.Sub B) :
    H.F s p⊓(A⊔B)=(H.F s p⊓A)⊔(H.F s p⊓B) := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  rintro x ⟨hx,t⟩
  rw [← H.fixed s p hx]
  obtain ⟨u,v,w,z,rfl⟩ := Submodule.mem_sup.mp t
  rw [map_add]
  exact Submodule.add_mem_sup ⟨H.projected _ _ _,a.keeps _ _ v⟩ ⟨H.projected _ _ _,b.keeps _ _ z⟩
end System


end SharpPeriods.MixedSubobjects
