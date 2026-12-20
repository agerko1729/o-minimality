module

public import PeriodRelativeBettiZero.Points

@[expose] public section

/-!
# Identifying two bases mapped to a common family of independent vectors
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Zero

open scoped BigOperators

open Module Function Set
open scoped Classical

variable {V W Z I J L : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
  (A : Basis I ℂ V) (B : Basis J ℂ W) (C : Basis L ℂ Z)

def Preserves (f : V →ₗ[ℂ] W) : Prop := ∀ i, ∃ j, f (A i) = B j

theorem hit (f : V →ₗ[ℂ] W) (h : Preserves A B f) (j : J) (u : V) (hu : f u = B j) :
    ∃ i, f (A i) = B j := by
  by_contra! hn
  have he : (B.coord j).comp f = 0 := by
    refine A.ext fun i => ?_
    obtain ⟨k,hk⟩ := h i
    have hne : k ≠ j := fun h' => hn i (hk.trans (congrArg B h'))
    simp [LinearMap.comp_apply,hk,hne]
  have hv := LinearMap.congr_fun he u
  simp [LinearMap.comp_apply,hu] at hv

theorem match_basis (u : V →ₗ[ℂ] Z) (v : W →ₗ[ℂ] Z) (w : V →ₗ[ℂ] W)
    (a : Preserves A C u) (b : Preserves B C v) (hi : Injective v) (hw : ∀ x, v (w x) = u x) :
    Preserves A B w := by
  intro i
  obtain ⟨k,hk⟩ := a i
  have hd := (hw (A i)).trans hk
  obtain ⟨j,hj⟩ := hit B C v b k _ hd
  exact ⟨j,hi (hd.trans hj.symm)⟩

theorem permutes (e : V ≃ₗ[ℂ] W) (h : Preserves A B e.toLinearMap) :
    ∃ f : I ≃ J, e = A.equiv B f := by
  choose f hf using h
  have hi : Injective f := fun i j he => A.injective (e.injective
    ((hf i).trans ((congrArg B he).trans (hf j).symm)))
  have hs : Surjective f := by
    intro j
    obtain ⟨i,he⟩ := hit A B e.toLinearMap (fun k => ⟨_,hf k⟩) j _ (e.apply_symm_apply (B j))
    exact ⟨i,B.injective ((hf i).symm.trans he)⟩
  let g := Equiv.ofBijective _ ⟨hi,hs⟩
  have he : e.toLinearMap = (A.equiv B g).toLinearMap := by
    apply A.ext
    intro i
    change e (A i) = A.equiv B g (A i)
    rw [Basis.equiv_apply]
    exact hf i
  exact ⟨g,LinearEquiv.ext (LinearMap.congr_fun he)⟩

end SharpPeriods.RelativeBetti.Zero
