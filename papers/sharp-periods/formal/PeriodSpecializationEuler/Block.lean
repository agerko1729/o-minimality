module

public import PeriodSpecializationEuler.Coordinates

@[expose] public section

/-!
# Commutation with a marked Euler operator
-/

namespace SharpPeriods.SpecializationEuler

open Function AlgebraicBundleGrowth SpecializationCenter SpecializationDixmier

set_option autoImplicit false

noncomputable section

/-!
## Subspaces killed by split polynomials with prescribed roots
-/

section uRoot

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] (E : Module.End K M)

theorem reorder (l t : List K) : Commute (factors E l) (factors E t) := by
  induction l with
  | nil => exact .one_left _
  | cons a _ ih => exact ((commutes E t).sub_left (Algebra.commutes a _)).mul_left ih

def block (S : Set K) : Submodule K M where
  carrier := {v | ∃ l : List K, (∀ c ∈ l, c ∈ S) ∧ factors E l v = 0}
  zero_mem' := ⟨[],by simp,by simp⟩
  smul_mem' a _ h := by
    obtain ⟨l,hl,he⟩ := h
    exact ⟨l,hl,by rw [map_smul,he,smul_zero]⟩
  add_mem' := by
    rintro v w ⟨l,hl,he⟩ ⟨t,ht,hf⟩
    refine ⟨l++t,fun _ h => (List.mem_append.mp h).elim (hl _) (ht _),?_⟩
    rw [append,map_add,Module.End.mul_apply _ _ w,hf,map_zero,add_zero,
      (reorder E l t).eq,Module.End.mul_apply,he,map_zero]

theorem block_mono : Monotone (block E) := by
  rintro S T h x ⟨l,hl,he⟩
  exact ⟨l,fun c hc => h (hl c hc),he⟩

theorem eigen_block {S : Set K} {c : K} (h : c ∈ S) : E.eigenspace c ≤ block E S := by
  intro v hv
  rw [← kernel] at hv
  exact ⟨[c],by simpa,by simpa only [cons,nil,mul_one] using LinearMap.mem_ker.mp hv⟩

theorem exists_root {S : Set K} {v : M} (hv : v ≠ 0) (h : v ∈ block E S) :
    ∃ c ∈ S, E.HasEigenvalue c := by
  obtain ⟨l,hl,he⟩ := h
  induction l with
  | nil => exact (hv he).elim
  | cons c l ih =>
    by_cases hc : factors E l v = 0
    · exact ih (fun _ h => hl _ (List.mem_cons_of_mem _ h)) hc
    · refine ⟨c,hl _ (List.mem_cons_self ..),Module.End.hasEigenvalue_of_hasEigenvector ⟨?_,hc⟩⟩
      change factors E l v ∈ E.eigenspace c
      rw [← kernel]
      exact he

end uRoot

/-!
## Transport between spectral subspaces
-/

section uShift

variable {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (f : M →ₗ[K] N) {E : Module.End K M} {F : Module.End K N} {a : K}

def Shifts (E : Module.End K M) (F : Module.End K N) (a : K) :=
  ∀ v, F (f v) = f (E v) + a • f v

variable {f} (h : Shifts f E F a)
include h

theorem Shifts.factor (c : K) (v : M) : difference F (c+a) (f v) = f (difference E c v) := by
  rw [value,h,add_smul,add_sub_add_right_eq_sub,value,map_sub,map_smul]

theorem Shifts.list (l : List K) (v : M) : factors F (l.map (· + a)) (f v) = f (factors E l v) := by
  induction l with
  | nil => rfl
  | cons c _ ih => rw [List.map_cons,cons,cons,Module.End.mul_apply,Module.End.mul_apply,ih,h.factor]

theorem Shifts.image {S T : Set K} (he : ∀ c ∈ S, c+a ∈ T) : Set.MapsTo f (block E S) (block F T) := by
  rintro v ⟨l,hl,hu⟩
  refine ⟨l.map (·+a),?_,by rw [h.list,hu,map_zero]⟩
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  exact he d (hl d hd)

omit h in
theorem intertwine (h : ∀ v, F (f v) = f (E v)) (l : List K) (v : M) :
    factors F l (f v) = f (factors E l v) := by
  have he : Shifts f E F 0 := by intro x; simp [h]
  simpa using he.list l v

omit h in
theorem image (h : ∀ v, F (f v) = f (E v)) (S : Set K) :
    Set.MapsTo f (block E S) (block F S) := by
  rintro v ⟨l,hl,he⟩
  exact ⟨l,hl,by rw [intertwine h,he,map_zero]⟩

omit h in
theorem preimage (h : ∀ v, F (f v) = f (E v)) (hi : Injective f) (S : Set K) {v : M}
    (hv : f v ∈ block F S) : v ∈ block E S := by
  obtain ⟨l,hl,he⟩ := hv
  exact ⟨l,hl,hi (by rw [← intertwine h,he,map_zero])⟩

end uShift

/-!
## Commutation with a marked Euler operator
-/

section uOperators

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K n M)
  (j : Fin n)

def grade : Symbol n → ℤ := Sum.elim (fun i => if i=j then 1 else 0) (fun i => if i=j then -1 else 0)

theorem shifts (s : Symbol n) : Shifts (P.action s) (euler P j) (euler P j) (grade j s : K) := by
  have he (i : Fin n) (v : M) : P.x j (P.x i v) = P.x i (P.x j v) := DFunLike.congr_fun (P.xx _ _).eq v
  have hf (i : Fin n) (v : M) : P.d j (P.d i v) = P.d i (P.d j v) := DFunLike.congr_fun (P.dd _ _).eq v
  rcases s with i|i
  · intro v
    change P.x j (P.d j (P.x i v)) = P.x i (P.x j (P.d j v)) + (grade j (.inl i) : K) • P.x i v
    rw [sub_eq_iff_eq_add'.mp (P.dx_apply j i v),map_add,he]
    by_cases h : i=j
    · simp [grade,h]
    · simp [grade,h,Ne.symm h]
  · intro v
    change P.x j (P.d j (P.d i v)) = P.d i (P.x j (P.d j v)) + (grade j (.inr i) : K) • P.d i v
    rw [hf,sub_eq_iff_eq_add'.mp (P.dx_apply i j (P.d j v))]
    by_cases h : i=j <;> simp [grade,h]

def irrational (K : Type) [Field K] : Set K := {b | ¬ ∃ q : ℚ, b = q}

theorem move [CharZero K] (i : ℤ) {b : K} (h : b ∈ irrational K) : b+i ∈ irrational K := by
  rintro ⟨q,hq⟩
  exact h ⟨q-i,by rw [Rat.cast_sub,Rat.cast_intCast,← hq,add_sub_cancel_right]⟩

theorem invariant_block [CharZero K] : P.Stable (block (euler P j) (irrational K)) :=
  fun i _ hv => (shifts P j i).image (fun _ h => move _ h) hv

theorem intertwines {N : Type} [AddCommGroup N] [Module K N] (Q : Weyl K n N) (f : M →ₗ[K] N)
    (h : AlgebraicBundlePush.Linear P Q f) (v : M) : euler Q j (f v) = f (euler P j v) := by
  change Q.action (.inl j) (Q.action (.inr j) (f v)) = f (P.action (.inl j) (P.action (.inr j) v))
  rw [h,h]

end uOperators

end
end SharpPeriods.SpecializationEuler
