module

public import PeriodSplitSymmetry

@[expose] public section

/-!
# The action of two unipotent operators on the space of comparisons is unipotent
-/

noncomputable section

namespace SharpPeriods.MonodromyHom

open Set Function Module
open scoped Classical
set_option autoImplicit false
variable {V U E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup E] [Module ℂ E]

variable (g : V ≃ₗ[ℂ] V) (h : U ≃ₗ[ℂ] U)
abbrev left (j : End ℂ U) : End ℂ (V →ₗ[ℂ] U) := LinearMap.compRight ℂ j
abbrev right (j : End ℂ V) : End ℂ (V →ₗ[ℂ] U) := LinearMap.lcomp ℂ U j
abbrev shift := left h.toLinearMap * right g.symm.toLinearMap
abbrev diff := shift g h-1
def Fixed (f : V →ₗ[ℂ] U) := ∀x,f (g x)=h (f x)

theorem evaluate (f : V →ₗ[ℂ] U) (x : V) : diff g h f (g x)=h (f x)-f (g x) := by
  change h (f (g.symm (g x)))-f (g x)=_
  rw [g.symm_apply_apply]

theorem fixed (f : V →ₗ[ℂ] U) : diff g h f=0 ↔ Fixed g h f := by
  constructor
  · intro t x
    have a := evaluate g h f x
    rw [t,LinearMap.zero_apply] at a
    exact (sub_eq_zero.mp a.symm).symm
  intro t
  ext y
  obtain ⟨x,rfl⟩ := g.surjective y
  rw [evaluate,t,sub_self,LinearMap.zero_apply]

theorem commute (p : End ℂ U) (q : End ℂ V) : Commute (left p) (right q) := rfl

theorem post (p : End ℂ U) (n : ℕ) : left (V:=V) p ^ n=left (p^n) := by
  induction n with
  | zero => rfl
  | succ n t => rw [pow_succ,t,pow_succ];rfl

theorem pre (q : End ℂ V) (n : ℕ) : right (U:=U) q ^ n=right (q^n) := by
  induction n with
  | zero => rfl
  | succ n t => rw [pow_succ,t,pow_succ'];rfl

theorem nil (a : IsNilpotent (g.toLinearMap-1)) (b : IsNilpotent (h.toLinearMap-1)) :
    IsNilpotent (diff g h) := by
  let A := h.toLinearMap-1
  let B := g.toLinearMap-1
  have i : IsNilpotent (left (V:=V) A) := by obtain ⟨n,w⟩ := b;exact ⟨n,by rw [post,w];rfl⟩
  have j : IsNilpotent (right (U:=U) B) := by
    obtain ⟨n,w⟩ := a
    refine ⟨n,?_⟩;rw [pre,w];ext f x;exact f.map_zero
  have k : Commute (right (U:=U) g.symm.toLinearMap) (right B) := by
    apply LinearMap.ext;intro f;ext x
    change f (g (g.symm x)-g.symm x)=f (g.symm (g x-x))
    rw [map_sub g.symm,g.symm_apply_apply,g.apply_symm_apply]
  have r : diff g h=right g.symm.toLinearMap * (left A-right B) := by
    ext f x
    change h (f (g.symm x))-f x=h (f (g.symm x))-f (g.symm x)-f (g (g.symm x)-g.symm x)
    rw [g.apply_symm_apply,map_sub];abel
  rw [r]
  apply ((commute _ _).symm.sub_right k).isNilpotent_mul_left
  rw [sub_eq_add_neg]
  exact (commute A B).neg_right.isNilpotent_add i j.neg


end SharpPeriods.MonodromyHom
