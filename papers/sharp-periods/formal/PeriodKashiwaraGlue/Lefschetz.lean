module

public import PeriodKashiwaraGlue.Injective

@[expose] public section

/-!
# Relative monodromy on the canonical vanishing weights
-/

noncomputable section

namespace SharpPeriods.KashiwaraGlue

open Set Function Module
open scoped Classical
set_option autoImplicit false

variable {R V E : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]


variable {f : V →ₗ[R] E} {g : E →ₗ[R] V} {W M : Flag R V} {P : Flag R E}
namespace Data
variable (h : Data f g W M P)
include h

theorem surjective (k : ℤ) (j : ℕ) (v : E) (x : v∈glue f g W P k⊓P (k-j)) :
    ∃ w∈glue f g W P k⊓P (k+j),((f.comp g)^j) w-v∈glue f g W P (k-1) ⊔ P (k-j-1) := by
  by_cases u : j=0
  · subst j
    exact ⟨v,by simpa using x,by simp⟩
  obtain ⟨y,hy,a⟩ := h.nearby.reach (k-1) (j+1) (k-j-2) (by omega) ⟨h.inside _ x.1,h.var _ x.2⟩
  rw [show k-j-2+2*↑(j+1)=k+j by omega] at hy
  have m := h.can _ hy.2
  refine ⟨f y,⟨image k hy.1,m⟩,Submodule.mem_sup_left (punctual k ?_ ?_)⟩
  · have b := move_power h.lower j m
    rw [show k+j-2*j=k-j by omega] at b
    exact h.vanishing.mono (show k-j≤k-1 by omega) ((P _).sub_mem b x.2)
  rw [map_sub,through,show k-2=k-1-1 by omega]
  rwa [pow_succ,End.mul_apply,LinearMap.comp_apply] at a

theorem relative : Relative (f.comp g) (glue f g W P) P :=
  ⟨h.bounded,h.vanishing,fun k _ u => image k (h.inside k u),h.lower,h.injective,h.surjective⟩

theorem graded_image (k j : ℤ) :
    (glue f g W P k ⊓ P j).map g ⊔ W (k-2) =
      (W (k-1) ⊓ M j).map (g.comp f) ⊔ W (k-2) := by
  apply le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
  · rintro _ ⟨v,⟨u,t⟩,rfl⟩
    by_cases e : j<k
    · obtain ⟨x,w,b⟩ := h.nearby.reach (k-1) 1 (j-2) (by omega) ⟨h.inside _ u,h.var _ t⟩
      simp only [Nat.cast_one,mul_one,sub_add_cancel,pow_one,sub_sub,one_add_one_eq_two] at w b
      simpa using Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_map_of_mem (f := g.comp f) w))
        (Submodule.mem_sup_right b)
    rw [h.sharper k] at u
    obtain ⟨_,⟨y,a,rfl⟩,z,b,rfl⟩ := Submodule.mem_sup.mp u
    have q : ((g.comp f)^1) y∈W (k-1-1)⊔M (j-2*↑(1:ℕ)) := by
      rw [pow_one,Nat.cast_one,mul_one]
      apply Submodule.mem_sup_right
      apply h.var j
      simpa using (P j).sub_mem t (h.vanishing.mono (le_of_not_gt e) b.1)
    obtain ⟨x,w,p⟩ := represent (h.nearby.weights.mono (by omega : k-1-1≤k-1)) a
      (h.nearby.reflect (k-1) 1 j (by omega) a q)
    rw [show k-1-1=k-2 by omega] at p
    rw [map_add]
    refine Submodule.mem_sup.mpr ⟨(g.comp f) x,⟨x,w,rfl⟩,_,(W _).add_mem (h.nearby.stable _ p) b.2,?_⟩
    rw [map_sub,LinearMap.comp_apply,LinearMap.comp_apply]
    abel
  rintro _ ⟨v,⟨t,u⟩,rfl⟩
  exact Submodule.mem_sup_left ⟨f v,⟨image k t,h.can j u⟩,rfl⟩
end Data


end SharpPeriods.KashiwaraGlue
