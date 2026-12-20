module

public import PeriodRelativeBettiCone.Square
public import PeriodRelativeBettiNerve.Restrict
public import PeriodCycles.Criterion

@[expose] public section

/-!
# Embedding and recovering single-degree singular chains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set CategoryTheory Topology Cycles.Chains

variable {X Y : TopCat.{0}}

def here (k : ℕ) (c : Chain X k) : Chains X := Pi.single k c

@[simp] theorem here_apply (k : ℕ) (c : Chain X k) : here k c k = c := Pi.single_eq_same _ _

theorem here_grade (k : ℕ) (c : Chain X k) : here k c ∈ degree X k :=
  fun i hi => Pi.single_eq_of_ne (by omega) _

theorem inside_at {A : Set X} {k : ℕ} {c : Chains X} (hc : c ∈ degree X k)
    (h : c k ∈ supports (within A k)) : c ∈ inside A := by
  intro i
  by_cases e : i = k
  · subst i;exact h
  rw [hc i (by omega)]
  exact Submodule.zero_mem _

theorem here_cycle {A : Set X} {k : ℕ} {c : Chain X k} (h : IsCycle A k c) :
    differential X (here k c) ∈ inside A := by
  have hd := (singular X).lowers (here_grade k c)
  cases k with
  | zero =>
    have he : differential X (here 0 c) = 0 := (singular X).neg_zero hd (by omega)
    rw [he];exact Submodule.zero_mem _
  | succ k =>
    refine inside_at (k := k) (by rw [show (k:ℤ) = ↑(k+1)-1 by omega]; exact hd) ?_
    change boundary _ _ (here (k+1) c (k+1)) ∈ _
    rw [here_apply]
    exact h

variable (f : C(Y,X)) (h : IsEmbedding f)

theorem send_mem (c : Chains Y) : send f c ∈ inside (range f) := by
  refine inside_send (A := Set.univ) (fun x _ => mem_range_self x) ?_
  exact fun _ _ _ _ => mem_univ _

include h

theorem send_injective : Function.Injective (send f) := fun _ _ e => funext fun i =>
  map_injective f h.injective i (congrFun e i)

theorem send_lift {k : ℤ} {x : Chains X} (hx : x ∈ degree X k) (hu : x ∈ inside (range f)) :
    ∃ y ∈ degree Y k, send f y = x := by
  let H := h.toHomeomorph
  let g : C(range f,Y) := ⟨H.symm,H.symm.continuous⟩
  have hg : f.comp g = incl (range f) := ContinuousMap.ext fun z => congrArg Subtype.val (H.apply_symm_apply z)
  choose a ha using fun i => (mapping_range _ _).ge (hu i)
  let y (i) := mapping g i (a i)
  have hy (i) : mapping f i (y i) = x i := by rw [show y i = _ from rfl,← mapping_comp,hg]; exact ha i
  exact ⟨y,fun i hi => map_injective f h.injective i (by rw [map_zero,hy,hx _ hi]),funext hy⟩

end SharpPeriods.Hyperdescent
