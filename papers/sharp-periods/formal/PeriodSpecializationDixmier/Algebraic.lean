module

public import PeriodSpecializationDixmier.Spectrum

@[expose] public section

/-!
# Algebraicity on every holonomic module
-/

namespace SharpPeriods.SpecializationDixmier

open Function AlgebraicBundleGrowth

set_option autoImplicit false

noncomputable section

/-!
## An injective endomorphism of a holonomic Weyl module is surjective
-/

section xInject

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
  (P : Weyl K n M) (E : Module.End K M) (h : P.Invariant E)
include h

theorem diff (c : K) : P.Invariant (difference E c) := by
  intro i
  exact (h i).sub_left (Algebra.commutes c _)

theorem surjective [CharZero K] (hp : P.Holonomic) (he : Injective E) : Surjective E := by
  by_contra! hu
  have hi (j : ℕ) : Injective (E^j) := by
    induction j with
    | zero => rw [pow_zero]; exact injective_id
    | succ j ih => rw [pow_succ]; exact ih.comp he
  have hs (j : ℕ) : (E^(j+1)).range < (E^j).range := by
    rw [pow_succ]
    refine lt_of_le_of_ne (fun _ ⟨v,hv⟩ => ⟨E v,hv⟩) (fun hh => hu ?_)
    intro v
    have hm : (E^j) v ∈ (E^j*E).range := hh.symm ▸ (show (E^j) v ∈ (E^j).range from ⟨v,rfl⟩)
    obtain ⟨u,hu⟩ := hm
    exact ⟨u,hi j hu⟩
  obtain ⟨l,hl⟩ := hp.length
  have hr := hl (l+1) (fun i => (E^(l+1-i)).range)
    (fun i _ => P.invariant_range _ (fun j => (h j).pow_left _)) (fun i hi => by
      rw [show l+1-i=(l+1-(i+1))+1 by omega]
      exact hs _)
  omega

theorem eigen [CharZero K] [IsAlgClosed K] [Uncountable K] [Nontrivial M] (hp : P.Holonomic) :
    ∃ (c : K) (v : M), v ≠ 0 ∧ E v = c • v := by
  obtain ⟨c,hc⟩ := spectrum (covered hp) E
  have he : (difference E c).ker ≠ ⊥ := fun hh => by
    have hi := LinearMap.ker_eq_bot.mp hh
    exact hc ⟨hi,surjective P _ (diff P E h c) hp hi⟩
  obtain ⟨v,hv,hn⟩ := (Submodule.ne_bot_iff _).mp he
  exact ⟨c,v,hn,sub_eq_zero.mp hv⟩

end xInject

/-!
## Split annihilators of a central operator
-/

section xList

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (E : Module.End K M)

def factors (l : List K) := (l.map (difference E)).prod

@[simp] theorem nil : factors E [] = 1 := rfl

@[simp] theorem cons (a : K) (l : List K) : factors E (a::l) = difference E a * factors E l := rfl

@[simp] theorem append (l t : List K) : factors E (l++t) = factors E l * factors E t := by
  simp [factors]

theorem commutes (l : List K) : Commute E (factors E l) := by
  induction l with
  | nil => exact .one_right E
  | cons a l ih => exact ((Commute.refl E).sub_right (Algebra.commutes a E).symm).mul_right ih

variable (P : Weyl K n M) (h : P.Invariant E)
include h

theorem invariant (l : List K) : P.Invariant (factors E l) := by
  intro i
  induction l with
  | nil => exact .one_left _
  | cons a l ih => exact (diff P E h a i).mul_left ih

theorem restricts (S : Submodule K M) (hS : P.Stable S) (he : ∀ v ∈ S, E v ∈ S) :
    (P.submodule S hS).Invariant (E.restrict he) := by
  intro i
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change E (((P.submodule S hS).action i v).val) = ((P.submodule S hS).action i (E.restrict he v)).val
  rw [P.act_sub,P.act_sub]
  exact DFunLike.congr_fun (h i).eq v.val

variable [CharZero K] [IsAlgClosed K] [Uncountable K] (hp : P.Holonomic)
include hp

theorem grows (l : List K) (hl : factors E l ≠ 0) :
    ∃ c, E.HasEigenvalue c ∧ (factors E l).ker < (factors E (c::l)).ker := by
  let f := factors E l
  let S := f.range
  have hs : P.Stable S := P.invariant_range _ (invariant E P h l)
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp hl)
  have he : ∀ v ∈ S, E v ∈ S := by
    rintro _ ⟨x,rfl⟩
    exact ⟨E x,DFunLike.congr_fun (commutes E l).symm.eq x⟩
  obtain ⟨c,v,hv,hh⟩ := eigen _ _ (restricts E P h S hs he) (hp.submodule S hs)
  have hz : v.val ≠ 0 := fun he => hv (Subtype.ext he)
  have hz' : E v.val = c • v.val := congrArg Subtype.val hh
  have hc := Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hz',hz⟩
  refine ⟨c,hc,lt_of_le_of_ne ?_ ?_⟩
  · intro x hx
    rw [LinearMap.mem_ker,cons,Module.End.mul_apply,LinearMap.mem_ker.mp hx,map_zero]
  · intro eq
    obtain ⟨x,hx⟩ := v.prop
    have hh : x ∈ (factors E (c::l)).ker := by
      change difference E c (f x) = 0
      rw [hx,value,hz',sub_self]
    exact hz (hx.symm.trans (LinearMap.mem_ker.mp (eq.symm ▸ hh)))

end xList

/-!
## Algebraicity on every holonomic module
-/

section xAnn

variable {K M : Type} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
  [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K n M) (E : Module.End K M) (h : P.Invariant E)
  (hp : P.Holonomic)
include h hp

theorem annihilator : ∃ l : List K, (∀ c ∈ l, E.HasEigenvalue c) ∧ factors E l = 0 := by
  classical
  by_contra! hn
  let T := {l : List K // ∀ c ∈ l, E.HasEigenvalue c}
  choose c hc he using fun i : T => grows E P h hp i (hn i i.prop)
  let next : T → T := fun i => ⟨c i :: i.val,by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hc i
    · exact i.prop a ha⟩
  let s : ℕ → T := fun j => next^[j] ⟨[],by simp⟩
  obtain ⟨l,hl⟩ := hp.length
  have ht := hl (l+1) (fun j => (factors E (s j)).ker)
    (fun j _ => P.invariant_ker _ (invariant E P h _))
    (fun j _ => by rw [show s (j+1) = next (s j) from iterate_succ_apply' next j _]; exact he (s j))
  omega

end xAnn

end
end SharpPeriods.SpecializationDixmier
