module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.SetTheory.Cardinal.Order

@[expose] public section

/-!
# Submodules of free modules of arbitrary rank over a principal ideal domain
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open Set Module
open scoped Classical

namespace Principal

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]

section Ordered

variable [LinearOrder ι] (a : ι → M →ₗ[R] R)

def below (i : ι) : Submodule R M where
  carrier := {x | ∀ j, i < j → a j x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy j h := by rw [map_add,hx j h,hy j h,add_zero]
  smul_mem' r x hx j h := by rw [map_smul,hx j h,smul_zero]

def coefficients (i : ι) : Ideal R := (below a i).map (a i)

variable [IsPrincipalIdealRing R]

def head (i : ι) : R := Submodule.IsPrincipal.generator (coefficients a i)

theorem head_mem (i : ι) : ∃ x ∈ below a i, a i x = head a i :=
  Submodule.IsPrincipal.generator_mem (coefficients a i)

def pivot (i : ι) := (head_mem a i).choose

theorem assigned (i : ι) : a i (pivot a i) = head a i := (head_mem a i).choose_spec.2

theorem higher {i j : ι} (h : i < j) : a j (pivot a i) = 0 :=
  (head_mem a i).choose_spec.1 _ h

theorem divisible (i : ι) {x : M} (hx : x ∈ below a i) : ∃ r : R, r * head a i = a i x := by
  have hh : a i x ∈ coefficients a i := ⟨x,hx,rfl⟩
  rw [← Submodule.IsPrincipal.span_singleton_generator (coefficients a i)] at hh
  exact Submodule.mem_span_singleton.mp hh

abbrev Leading := {i : ι // head a i ≠ 0}

def vectors (i : Leading a) := pivot a i

theorem independent [IsDomain R] : LinearIndependent R (vectors a) := by
  rw [linearIndependent_iff']
  intro S g he i hi
  by_contra hn
  let T := S.filter (fun j => g j ≠ 0)
  have ht : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  let j := T.max' ht
  have hj : j ∈ S ∧ g j ≠ 0 := Finset.mem_filter.mp (T.max'_mem ht)
  have hz (l) (hl : l ∈ S) (hne : l ≠ j) : g l • a j.val (vectors a l) = 0 := by
    by_cases h₀ : g l = 0
    · simp [h₀]
    have hh : l < j := lt_of_le_of_ne (T.le_max' l (Finset.mem_filter.mpr ⟨hl,h₀⟩)) hne
    rw [vectors,higher a hh,smul_zero]
  have eq := congrArg (a j.val) he
  simp only [map_sum,map_smul,map_zero] at eq
  rw [Finset.sum_eq_single_of_mem j hj.1 hz,vectors,assigned,smul_eq_mul] at eq
  exact mul_ne_zero hj.2 j.2 eq

theorem spans [WellFoundedLT ι] (h : ∀ x : M, x ≠ 0 → ∃ i, a i x ≠ 0 ∧ x ∈ below a i) :
    ⊤ ≤ Submodule.span R (range (vectors a)) := by
  let S := Submodule.span R (range (vectors a))
  suffices hh : ∀ i x, a i x ≠ 0 → x ∈ below a i → x ∈ S by
    intro x _
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨i,hi,h'⟩ := h x hx
    exact hh i x hi h'
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro x hn hx
    obtain ⟨r,hr⟩ := divisible a i hx
    have hi : head a i ≠ 0 := fun h₀ => hn (by simp [← hr,h₀])
    let y := x - r • pivot a i
    have h₀ (j : ι) (hj : i ≤ j) : a j y = 0 := by
      unfold y
      rw [map_sub,map_smul]
      rcases hj.eq_or_lt with rfl | hj
      · rw [assigned,smul_eq_mul,hr,sub_self]
      · rw [higher a hj,hx _ hj,smul_zero,sub_self]
    have hy : y ∈ S := by
      by_cases hz : y = 0
      · rw [hz]; exact S.zero_mem
      obtain ⟨j,hn,hb⟩ := h y hz
      exact ih j (lt_of_not_ge (fun he => hn (h₀ _ he))) y hn hb
    have hv : pivot a i ∈ S := Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    simpa [y] using S.add_mem hy (S.smul_mem r hv)

end Ordered

variable [IsDomain R] [IsPrincipalIdealRing R]

theorem free_injective (f : M →ₗ[R] (ι →₀ R)) (hf : Function.Injective f) : Free R M := by
  obtain ⟨o,w⟩ := exists_wellFoundedLT ι
  let _ : LinearOrder ι := o
  let _ : WellFoundedLT ι := w
  let a (i : ι) : M →ₗ[R] R := (Finsupp.lapply i).comp f
  refine Free.of_basis (Basis.mk (independent a) (spans a fun x hx => ?_))
  have hn : (f x).support.Nonempty := Finsupp.support_nonempty_iff.mpr (by simpa using hf.ne hx)
  let i := (f x).support.max' hn
  refine ⟨i,Finsupp.mem_support_iff.mp ((f x).support.max'_mem hn),fun j hj => ?_⟩
  by_contra h
  exact hj.not_ge ((f x).support.le_max' j (Finsupp.mem_support_iff.mpr h))

/-- The ambient module may have infinite rank, as for singular chains. -/
theorem submodule_free [Free R M] (N : Submodule R M) : Free R N := by
  let b := Free.chooseBasis R M
  exact free_injective (b.repr.toLinearMap.comp N.subtype) (b.repr.injective.comp Subtype.val_injective)

end Principal

end SharpPeriods.RelativeBetti
