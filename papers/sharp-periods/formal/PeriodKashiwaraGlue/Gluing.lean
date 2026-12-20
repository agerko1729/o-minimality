module

public import PeriodKashiwaraGlue.Reach

@[expose] public section

/-!
# Canonical vanishing-cycle weights from the two gluing arrows
-/

noncomputable section

namespace SharpPeriods.KashiwaraGlue

open Set Function Module
open scoped Classical
set_option autoImplicit false

variable {R V E : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]



section
variable (f : V →ₗ[R] E) (g : E →ₗ[R] V) (W M : Flag R V) (P : Flag R E)

structure Data : Prop where
  nearby : Relative (g.comp f) W M
  vanishing : Bounded P
  can : ∀ k,MapsTo f (M k) (P k)
  var : ∀ k,MapsTo g (P k) (M (k-2))

abbrev supported (g : E →ₗ[R] V) (W : Flag R V) (P : Flag R E) (k : ℤ) := P k ⊓ (W (k-2)).comap g
def glue (k : ℤ) := (W (k-1)).map f ⊔ (P k ⊓ (W (k-1)).comap g)

structure Support (L : Flag R E) : Prop where
  can : ∀ k,MapsTo f (W (k-1)) (L k)
  var : ∀ k,MapsTo g (L k) (W (k-1))
  spans : ∀ k,L k≤(W (k-1)).map f ⊔ (L k ⊓ (W (k-2)).comap g)
  direct : ∀ k,(W (k-1)).map f ⊓ (W (k-2)).comap g ≤ L (k-1)

theorem through (j : ℕ) (x : E) : g (((f.comp g)^j) x)=((g.comp f)^j) (g x) := by
  induction j with
  | zero => simp
  | succ j t => rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,LinearMap.comp_apply,LinearMap.comp_apply,t]
end
variable {f : V →ₗ[R] E} {g : E →ₗ[R] V} {W M : Flag R V} {P : Flag R E}
namespace Data
variable (h : Data f g W M P)
include h

theorem bounded : Bounded (glue f g W P) := by
  have w := h.nearby.weights
  have p := h.vanishing
  obtain ⟨a,A⟩ := w.first
  obtain ⟨b,B⟩ := p.first
  obtain ⟨c,C⟩ := w.last
  obtain ⟨d,D⟩ := p.last
  refine ⟨?_,⟨min a b,?_⟩,⟨max c d+1,?_⟩⟩
  · intro i j t
    have e := w.mono (sub_le_sub_right t 1)
    exact sup_le_sup (Submodule.map_mono e) (inf_le_inf (p.mono t) (Submodule.comap_mono e))
  · have u := bot_unique ((w.mono (by omega : min a b-1≤a)).trans_eq A)
    have v := bot_unique ((p.mono (min_le_right a b)).trans_eq B)
    simp [glue,u,v]
  have u := top_unique (C.ge.trans (w.mono (le_max_left c d)))
  have v := top_unique (D.ge.trans (p.mono (by omega : d≤max c d+1)))
  simp [glue,u,v]

theorem lower (k : ℤ) : MapsTo (f.comp g) (P k) (P (k-2)) :=
  fun _ u => h.can _ (h.var k u)

theorem inside (k : ℤ) : MapsTo g (glue f g W P k) (W (k-1)) := by
  intro x t
  obtain ⟨_,⟨v,u,rfl⟩,y,p,rfl⟩ := Submodule.mem_sup.mp t
  rw [map_add]
  exact (W _).add_mem (h.nearby.stable _ u) p.2

theorem sharper (k : ℤ) : glue f g W P k=(W (k-1)).map f ⊔ supported g W P k := by
  have w := h.nearby.weights.mono (by omega : k-2≤k-1)
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le_sup_left (inf_le_inf_left _ (Submodule.comap_mono w)) _)
  rintro x ⟨a,b⟩
  obtain ⟨v,u,t⟩ := h.nearby.reach (k-1) 1 (k-2) (by omega) ⟨b,h.var k a⟩
  simp only [Nat.cast_one,mul_one,sub_add_cancel,pow_one,LinearMap.comp_apply,sub_sub,one_add_one_eq_two] at u t
  refine Submodule.mem_sup.mpr ⟨f v,⟨v,u.1,rfl⟩,x-f v,⟨(P k).sub_mem a (h.can _ u.2),?_⟩,by abel⟩
  change g (x-f v)∈W (k-2)
  rw [map_sub,← neg_sub (g (f v)) (g x)]
  exact (W _).neg_mem t
end Data


end SharpPeriods.KashiwaraGlue
