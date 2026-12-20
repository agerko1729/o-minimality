module

public import PeriodSpecializationRoots.Spectral

@[expose] public section

/-!
# Uniform spectral gap and nilpotence
-/

namespace SharpPeriods.SpecializationRoots

open Set Function AlgebraicBundleGrowth SpecializationDixmier SpecializationEuler SpecializationGraded

set_option autoImplicit false

noncomputable section

/-!
## The decreasing left-module filtration
-/

section kV

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
variable {n : ℕ} {P : Weyl K n M} {i : Fin n} (T : Filtration P i)

/-- In every finite quotient only roots of the normal Euler operator
at least `a-1` are admitted. The shift by one uses left modules. -/
def V (a : ℚ) := ⨅ j, relative (T.euler_stable j) (Ici (a-1))

theorem mem {a : ℚ} {v : M} : v ∈ V T a ↔ ∀ j, v ∈ relative (T.euler_stable j) (Ici (a-1)) :=
  Submodule.mem_iInf _

theorem anti : Antitone (V T) := fun _ _ h => iInf_mono fun _ =>
  subset _ (Ici_subset_Ici.mpr (sub_le_sub_right h _))

theorem eulerV (a : ℚ) : Stable (euler P i) (V T a) := by
  intro _ hv
  exact (mem T).mpr fun j => stable _ _ ((mem T).mp hv j)

variable [CharZero K]

theorem actV (s : Symbol n) (a : ℚ) : MapsTo (P.action s) (V T a) (V T (a + grade i s)) := by
  intro v hv
  refine (mem T).mpr fun j => ?_
  let k := grade i s
  obtain ⟨l,hl,hx⟩ := (mem T).mp hv (j+k)
  refine ⟨l.map (· + (k:ℚ)),?_,?_⟩
  · intro c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    have hh : a-1 ≤ b := hl _ hb
    change a + k - 1 ≤ b + k
    linarith
  have he := (shifts P i s).list (l.map (fun c : ℚ => (c:K))) v
  have he' : product (euler P i) (l.map (· + (k:ℚ))) (P.action s v) =
      P.action s (product (euler P i) l v) := by
    simpa only [product,List.map_map,comp_def,Rat.cast_add,Rat.cast_intCast] using he
  rw [he']
  exact T.mono (by simp [degree,k]) (T.action s _ hx)

theorem multiply (a : ℚ) : MapsTo (P.x i) (V T a) (V T (a+1)) := by
  simpa [grade,Weyl.action] using actV T (.inl i) a

theorem differentiate (a : ℚ) : MapsTo (P.d i) (V T a) (V T (a-1)) := by
  simpa [grade,Weyl.action,sub_eq_add_neg] using actV T (.inr i) a

end kV

/-!
## Uniform root bounds on integer bands
-/

section kData

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
variable {n : ℕ} {P : Weyl K n M} {i : Fin n} (T : Filtration P i)

structure Data where
  roots : List ℚ
  equation : T.Bernstein (roots.map (fun a : ℚ => (a : K)))
  exhaustive : ⨆ j, T.V j = ⊤

namespace Data
variable {T} (F : Data T)

def values (j : ℤ) := F.roots.map (· - (j : ℚ))

theorem range_values {b : ℚ} {j : ℤ} : b ∈ F.values j ↔ ∃ c ∈ F.roots, c-j=b :=
  List.mem_map

def spectral : Set ℚ := {b | ∃ j, b ∈ F.values j}

theorem bounded : ∃ c : ℚ, ∀ a ∈ F.roots,-c ≤ a ∧ a ≤ c := by
  induction F.roots with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨max |a| c,?_⟩
    intro z hz
    rw [← abs_le]
    rcases List.mem_cons.mp hz with rfl | h
    · exact le_max_left ..
    exact (abs_le.mpr (hc _ h)).trans (le_max_right ..)

include F in
theorem member (v : M) : ∃ j, v ∈ T.V j :=
  (Submodule.mem_iSup_of_directed _ T.mono.directed_le).mp (by rw [F.exhaustive]; trivial)

variable [CharZero K]
theorem move (j : ℤ) : MapsTo (product (euler P i) (F.values j)) (T.V j) (T.V (j-1)) := by
  intro v hv
  simpa only [SetLike.mem_coe,product,values,List.map_map,comp_def,Rat.cast_sub,Rat.cast_intCast]
    using F.equation j hv

theorem band (j k : ℤ) : ∃ l : List ℚ, (∀ c ∈ l, ∃ b ≤ j, c ∈ F.values b) ∧
    MapsTo (product (euler P i) l) (T.V j) (T.V k) := by
  suffices hh : ∀ t : ℕ, ∃ l : List ℚ, (∀ c ∈ l, ∃ b ≤ j, c ∈ F.values b) ∧
      MapsTo (product (euler P i) l) (T.V j) (T.V (j-t)) by
    obtain ⟨l,hl,h⟩ := hh (j-k).toNat
    exact ⟨l,hl,fun _ hv => T.mono (by omega) (h hv)⟩
  intro t
  induction t with
  | zero =>
    rw [Nat.cast_zero,sub_zero]
    exact ⟨[],by simp,fun _ h => h⟩
  | succ t ih =>
    obtain ⟨l,hl,h⟩ := ih
    refine ⟨F.values (j-t) ++ l,fun c hc => (List.mem_append.mp hc).elim
      (fun he => ⟨j-t,by omega,he⟩) (hl c),?_⟩
    rw [concat,Nat.cast_succ,sub_add_eq_sub_sub]
    exact fun _ hv => F.move _ (h hv)
end Data

end kData

/-!
## Cofinality of the integer and rational filtrations
-/

section kBounds

namespace Data
variable {K M : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
variable {n : ℕ} {P : Weyl K n M} {i : Fin n} (T : Filtration P i)
variable {T} (F : Data T)
include F

theorem lower {a : ℚ} {j : ℤ} (h : ∀ c ∈ F.roots,a-1 ≤ c-j) : T.V j ≤ V T a := by
  intro v hv
  refine (mem T).mpr fun k => ?_
  obtain ⟨l,hl,hk⟩ := F.band j k
  refine ⟨l,fun c hc => ?_,hk hv⟩
  obtain ⟨b,hb,he⟩ := hl c hc
  obtain ⟨d,hd,rfl⟩ := F.range_values.mp he
  exact (h d hd).trans (sub_le_sub_left (Int.cast_le.mpr hb) _)

theorem upper {a : ℚ} {j : ℤ} (h : ∀ c ∈ F.roots,c-j < a) : V T a ≤ T.V j := by
  intro v hv
  have hh (n : ℕ) : v ∈ T.V (j+n) → v ∈ T.V j := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro hz
      let k := j + (n+1:ℕ)
      have hk : v ∈ T.V (k-1) := by
        apply exclude _ (Ici (a-1)) (F.values k) _ ((mem T).mp hv (k-1)) (F.move k hz)
        intro c hc
        obtain ⟨d,hd,rfl⟩ := F.range_values.mp hc
        have he := h d hd
        have ht : (j:ℚ) + 1 ≤ (k:ℚ) := by exact_mod_cast (show j+1 ≤ k by dsimp [k]; omega)
        change ¬ a-1 ≤ d-k
        linarith
      exact ih (T.mono (by dsimp [k]; omega) hk)
  obtain ⟨k,hk⟩ := F.member v
  exact hh (k-j).toNat (T.mono (by omega) hk)

theorem deep (a : ℚ) : ∃ j, T.V j ≤ V T a := by
  obtain ⟨c,hc⟩ := F.bounded
  obtain ⟨j,hj⟩ := exists_int_lt (-c-a)
  exact ⟨j,F.lower fun d hd => by linarith [(hc d hd).1]⟩

theorem level (a : ℚ) : ∃ j, V T a ≤ T.V j := by
  obtain ⟨c,hc⟩ := F.bounded
  obtain ⟨j,hj⟩ := exists_int_gt (c-a)
  exact ⟨j,F.upper fun d hd => by linarith [(hc d hd).2]⟩

theorem finiteStep (j : ℤ) : ∃ a, T.V j ≤ V T a := by
  obtain ⟨c,hc⟩ := F.bounded
  exact ⟨-c-j,F.lower fun d hd => by linarith [(hc d hd).1]⟩

theorem belongs (v : M) : ∃ a, v ∈ V T a := by
  obtain ⟨j,hj⟩ := F.member v
  obtain ⟨a,ha⟩ := F.finiteStep j
  exact ⟨a,ha hj⟩
end Data

end kBounds

/-!
## Uniform spectral gap and nilpotence
-/

section kBand

open scoped Classical
namespace Data
variable {K M : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
variable {n : ℕ} {P : Weyl K n M} {i : Fin n} (T : Filtration P i)
variable {T} (F : Data T)
include F

theorem narrow (a : ℚ) (j : ℤ) : ∃ l : List ℚ, (∀ c ∈ l, c ∈ F.spectral ∧ a-1 ≤ c) ∧
    MapsTo (product (euler P i) l) (V T a) (T.V j) := by
  obtain ⟨k,hk⟩ := F.level a
  obtain ⟨l,hl,he⟩ := F.band k j
  let S := Ici (a-1)
  let t := l.filter (fun c => @decide (c ∈ S) (Classical.propDecidable _))
  refine ⟨t,?_,fun _ hv => keep (T.euler_stable j) S l ((mem T).mp hv j) (he (hk hv))⟩
  intro c hc
  obtain ⟨hc,hs⟩ := List.mem_filter.mp hc
  obtain ⟨y,_,hy⟩ := hl c hc
  exact ⟨⟨y,hy⟩,@of_decide_eq_true _ (Classical.propDecidable (c ∈ S)) hs⟩

theorem gap {a b : ℚ} (h : ∀ c ∈ F.spectral, a-1 ≤ c → b-1 ≤ c) : V T a ≤ V T b := by
  intro v hv
  refine (mem T).mpr fun k => ?_
  obtain ⟨l,hl,he⟩ := F.narrow a k
  exact ⟨l,fun c hc => h c (hl c hc).1 (hl c hc).2,he hv⟩

theorem nil {a b : ℚ} (h : ∀ c ∈ F.spectral,a-1 < c → b-1 ≤ c) :
    ∃ k : ℕ, MapsTo (factor (euler P i) (a-1)^k) (V T a) (V T b) := by
  obtain ⟨j,hj⟩ := F.deep b
  obtain ⟨l,hl,he⟩ := F.narrow a j
  have hh (c) (hc : c ∈ l) : c = a-1 ∨ c ∈ Ici (b-1) := by
    obtain ⟨hc,hh⟩ := hl c hc
    exact hh.eq_or_lt.elim (fun e => .inl e.symm) (fun h' => .inr (h c hc h'))
  refine ⟨l.length,fun _ hv => (mem T).mpr fun k => ?_⟩
  exact flatten _ (T.euler_stable k) _ (hj.trans (iInf_le _ k))
    (reduce (T.euler_stable j) l hh (he hv))
end Data

end kBand

end
end SharpPeriods.SpecializationRoots
