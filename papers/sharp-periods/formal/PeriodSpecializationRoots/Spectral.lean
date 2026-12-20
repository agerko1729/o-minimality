module

public import PeriodSpecializationInitial.Theorem

@[expose] public section

/-!
# Eliminating roots outside a prescribed set
-/

namespace SharpPeriods.SpecializationRoots

open Set Function AlgebraicBundleGrowth SpecializationDixmier SpecializationEuler SpecializationGraded

set_option autoImplicit false

noncomputable section

/-!
## Products of translated Euler operators and rational roots
-/

section kProducts

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
variable (E : Module.End K M)

def factor (c : ℚ) := difference E (c : K)
def product (l : List ℚ) := factors E (l.map (fun c : ℚ => (c : K)))

theorem eval (c : ℚ) (v : M) : factor E c v = E v - (c : K) • v := value _ _ _
theorem first (c : ℚ) (l : List ℚ) : product E (c::l) = factor E c * product E l := by
  rw [product,List.map_cons,cons]; rfl

theorem concat (l t : List ℚ) : product E (l++t) = product E l * product E t := by
  simp only [product,List.map_append,append]

theorem flip (l t : List ℚ) : Commute (product E l) (product E t) := reorder _ _ _

theorem commute (c : ℚ) (l : List ℚ) : Commute (factor E c) (product E l) :=
  by simpa only [first,show product E [] = 1 from rfl,mul_one] using flip E [c] l

theorem power (c : ℚ) (n : ℕ) : product E (List.replicate n c) = factor E c ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,first,ih,pow_succ']

abbrev Stable (U : Submodule K M) := Set.MapsTo E U U

variable {E} {U : Submodule K M} (h : Stable E U)
include h

theorem Stable.one (c : ℚ) : Set.MapsTo (factor E c) U U := by
  intro v hv
  rw [eval]
  exact U.sub_mem (h hv) (U.smul_mem _ hv)

theorem Stable.all (l : List ℚ) : Set.MapsTo (product E l) U U := by
  induction l with
  | nil => exact fun _ hv => hv
  | cons c l ih => rw [first]; exact fun _ hv => h.one c (ih hv)

omit h in
theorem cancel [CharZero K] {a b : ℚ} (he : a ≠ b) {v : M} (ha : factor E a v ∈ U) (hb : factor E b v ∈ U) :
    v ∈ U := by
  have hh := U.sub_mem hb ha
  rw [eval,eval,sub_sub_sub_cancel_left,← sub_smul] at hh
  exact (U.smul_mem_iff (sub_ne_zero.mpr (Rat.cast_injective.ne he))).mp hh

end kProducts

/-!
## Spectral subspaces modulo a stable subspace
-/

section kRelative

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
variable {E : Module.End K M}
variable {U : Submodule K M} (h : Stable E U)

def relative (S : Set ℚ) : Submodule K M where
  carrier := {v | ∃ l : List ℚ, (∀ c ∈ l, c ∈ S) ∧ product E l v ∈ U}
  zero_mem' := ⟨[],by simp,by simp⟩
  smul_mem' a _ hv := by
    obtain ⟨l,hl,he⟩ := hv
    exact ⟨l,hl,by rw [map_smul]; exact U.smul_mem _ he⟩
  add_mem' := by
    rintro v w ⟨l,hl,he⟩ ⟨t,ht,hf⟩
    refine ⟨l++t,fun _ ha => (List.mem_append.mp ha).elim (hl _) (ht _),?_⟩
    rw [concat,map_add,Module.End.mul_apply _ _ w,(flip E l t).eq,Module.End.mul_apply]
    exact U.add_mem (h.all t he) (h.all l hf)

theorem stable (S : Set ℚ) : Stable E (relative h S) := by
  rintro v ⟨l,hl,he⟩
  exact ⟨l,hl,by rw [← Module.End.mul_apply,show product E l * E = E * product E l from
    (commutes _ _).symm.eq]; exact h he⟩

theorem inflate (S : Set ℚ) : U ≤ relative h S := fun _ hv => ⟨[],by simp,hv⟩

theorem subset {S T : Set ℚ} (hs : S ⊆ T) : relative h S ≤ relative h T := by
  rintro _ ⟨l,hl,hv⟩
  exact ⟨l,fun c hc => hs (hl c hc),hv⟩

theorem flatten {V : Submodule K M} (g : Stable E V) (S : Set ℚ) (hu : U ≤ relative g S) :
    relative h S ≤ relative g S := by
  rintro _ ⟨l,hl,hv⟩
  obtain ⟨t,ht,hx⟩ := hu hv
  exact ⟨t++l,fun _ hw => (List.mem_append.mp hw).elim (ht _) (hl _),by rw [concat]; exact hx⟩

theorem increase {V : Submodule K M} (g : Stable E V) (hu : U ≤ V) (S : Set ℚ) :
    relative h S ≤ relative g S := flatten h g S (hu.trans (inflate g S))

include h
theorem strip [CharZero K] {c : ℚ} {S : Set ℚ} (hc : c ∉ S) {v : M} (hv : v ∈ relative h S)
    (he : factor E c v ∈ U) : v ∈ U := by
  obtain ⟨l,hl,hm⟩ := hv
  induction l with
  | nil => exact hm
  | cons b l ih =>
    have hr : factor E c (product E l v) ∈ U := by
      rw [← Module.End.mul_apply,(commute E c l).eq]
      exact h.all l he
    have hz : c ≠ b := fun e => hc (e.symm ▸ hl b (List.mem_cons_self ..))
    rw [first] at hm
    exact ih (fun _ ha => hl _ (List.mem_cons_of_mem _ ha)) (cancel hz hr hm)

end kRelative

/-!
## Eliminating roots outside a prescribed set
-/

section kCut

open scoped Classical
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
variable {E : Module.End K M}
variable {U : Submodule K M} (h : Stable E U)

theorem absorb {c : ℚ} {S : Set ℚ} (hc : c ∈ S) {v : M}
    (he : factor E c v ∈ relative h S) : v ∈ relative h S := by
  obtain ⟨l,hl,hm⟩ := he
  refine ⟨c::l,fun x hx => (List.mem_cons.mp hx).elim (· ▸ hc) (hl _),?_⟩
  rw [first,(commute E c l).eq]
  exact hm

theorem reduce {c : ℚ} {S : Set ℚ} (l : List ℚ) (hl : ∀ b ∈ l, b=c ∨ b ∈ S)
    {v : M} (he : product E l v ∈ U) : (factor E c ^ l.length) v ∈ relative h S := by
  induction l generalizing v with
  | nil => exact inflate h S he
  | cons b l ih =>
    rw [first,(commute E b l).eq] at he
    have ht := ih (fun _ hx => hl _ (List.mem_cons_of_mem _ hx)) he
    rcases hl b (List.mem_cons_self ..) with rfl | hb
    · rw [List.length_cons,pow_succ]; exact ht
    have hh : Commute (factor E c ^ l.length) (factor E b) :=
      by rw [← power E c]; exact (commute E b _).symm
    rw [← Module.End.mul_apply,hh.eq] at ht
    rw [List.length_cons,pow_succ']
    exact (stable h S).one c (absorb h hb ht)

variable [CharZero K]

theorem keep (S : Set ℚ) (l : List ℚ) {v : M} (hv : v ∈ relative h S) (he : product E l v ∈ U) :
    product E (l.filter (· ∈ S)) v ∈ U := by
  induction l generalizing v with
  | nil => exact he
  | cons c l ih =>
    rw [first] at he
    by_cases hc : c ∈ S
    · rw [List.filter_cons_of_pos (p := fun b => decide (b ∈ S)) (decide_eq_true hc),first,(commute E c _).eq]
      rw [(commute E c l).eq] at he
      exact ih ((stable h S).one c hv) he
    rw [List.filter_cons_of_neg (by simpa using hc)]
    exact ih hv (strip h hc ((stable h S).all l hv) he)

theorem exclude (S : Set ℚ) (l : List ℚ) (hl : ∀ c ∈ l, c ∉ S)
    {v : M} (hv : v ∈ relative h S) (he : product E l v ∈ U) : v ∈ U := by
  have hx := keep h S l hv he
  have hnil : l.filter (· ∈ S) = [] := List.filter_eq_nil_iff.mpr (by simpa using hl)
  rw [hnil] at hx
  exact hx

end kCut

end
end SharpPeriods.SpecializationRoots
