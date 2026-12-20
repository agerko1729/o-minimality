module

public import PeriodKashiwaraGlue.Kernel

@[expose] public section

/-!
# The shifted intermediate extension and the strict morphism from shriek to star
-/

noncomputable section

namespace SharpPeriods.KashiwaraGlue

open Set Function Module
open scoped Classical
set_option autoImplicit false

variable {R V E : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]



variable (N : End R V) (W M : Flag R V)
abbrev middleM (j : ℤ) := (M (j-2)).comap N.range.subtype
abbrev middle := glue N.rangeRestrict N.range.subtype W (middleM N M)

theorem middle_star (k : ℤ) : middle N W M k=(openStar N W M k).comap N.range.subtype := by
  apply le_antisymm
  · intro x hx
    obtain ⟨_,⟨v,hv,rfl⟩,w,p,rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.add_mem_sup ⟨v,hv,rfl⟩ p
  intro x hx
  obtain ⟨_,⟨v,hv,rfl⟩,w,p,e⟩ := Submodule.mem_sup.mp hx
  have t : (x-N.rangeRestrict v).val=w := by change x.val-N v=w;exact (eq_sub_of_add_eq' e).symm
  refine Submodule.mem_sup.mpr ⟨_,⟨v,hv,rfl⟩,x-N.rangeRestrict v,?_,by abel⟩
  change (x-N.rangeRestrict v).val∈M (k-2) ∧ (x-N.rangeRestrict v).val∈W (k-1)
  rwa [t]

namespace Relative
variable {N W M} (h : Relative N W M)
include h
theorem middleData : Data N.rangeRestrict N.range.subtype W M (middleM N M) := by
  obtain ⟨t,⟨a,b⟩,⟨c,d⟩⟩ := h.relative.shift 2
  have e : Bounded (middleM N M) := by
    refine ⟨fun _ _ u => Submodule.comap_mono (t u),⟨a,?_⟩,⟨c,?_⟩⟩
    · change ((KashiwaraGlue.shift M 2) a).comap _=⊥
      simp [b]
    change ((KashiwaraGlue.shift M 2) c).comap _=⊤
    simp [d]
  exact ⟨h,e,h.move,fun _ _ u => u⟩

theorem strict (k : ℤ) (t : (M k).map N=M (k-2) ⊓ N.range) :
    (openShriek N W M k).map N=openStar N W M k⊓N.range := by
  apply le_antisymm
  · rintro _ ⟨x,u,rfl⟩
    refine ⟨?_,⟨x,rfl⟩⟩
    obtain ⟨_,⟨v,hv,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp u
    rw [map_add,LinearMap.id_apply]
    exact Submodule.add_mem_sup ⟨v,hv,rfl⟩ ⟨h.move _ hz.1,hz.2⟩
  rintro y ⟨u,r⟩
  obtain ⟨_,⟨v,hv,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp u
  have p : z∈N.range := by simpa using N.range.sub_mem r (LinearMap.mem_range_self N v)
  obtain ⟨x,hx,rfl⟩ := t.ge ⟨hz.1,p⟩
  exact ⟨v+x,Submodule.add_mem_sup ⟨v,hv,rfl⟩ ⟨hx,hz.2⟩,map_add _ _ _⟩
end Relative


end SharpPeriods.KashiwaraGlue
