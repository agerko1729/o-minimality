module

public import PeriodSpecializationRoots.Bounds

@[expose] public section

/-!
# Left V-filtration before imposing coherence
-/

namespace SharpPeriods.SpecializationRoots

open Set Function AlgebraicBundleGrowth SpecializationDixmier SpecializationEuler SpecializationGraded

set_option autoImplicit false

noncomputable section

/-!
## Rational jumps on a single discrete grid
-/

section kGrid

def IntegralAt (m : ℕ) (c : ℚ) := ∃ k : ℤ,c*m=k

theorem scale {m : ℕ} {c : ℚ} (h : IntegralAt m c) (n : ℕ) : IntegralAt (m*n) c := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j*n,by rw [Nat.cast_mul,← mul_assoc,hj,Int.cast_mul,Int.cast_natCast]⟩

theorem denominators (l : List ℚ) : ∃ m : ℕ, 0 < m ∧ ∀ c ∈ l, IntegralAt m c := by
  induction l with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons c l ih =>
    obtain ⟨m,hm,h⟩ := ih
    refine ⟨m*c.den,mul_pos hm c.den_pos,?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with e | hd
    · subst d
      rw [mul_comm]
      exact scale ⟨c.num,c.mul_den_eq_num⟩ m
    exact scale (h d hd) _

def tick (m : ℕ) (k : ℤ) : ℚ := k/m

theorem adjacent {m : ℕ} (hm : 0 < m) {j : ℤ} {c : ℚ} (h : IntegralAt m c)
    (hc : tick m j < c) : tick m (j+1) ≤ c := by
  obtain ⟨k,hk⟩ := h
  have hp : 0 < (m:ℚ) := Nat.cast_pos.mpr hm
  apply (div_le_iff₀ hp).mpr
  rw [hk,Int.cast_le]
  have hlt := (div_lt_iff₀ hp).mp hc
  rw [hk,Int.cast_lt] at hlt
  omega

theorem covers {m : ℕ} (hm : 0 < m) (a : ℚ) : ∃ j : ℤ, tick m j ≤ a ∧ a < tick m (j+1) := by
  have hp : 0 < (m:ℚ) := Nat.cast_pos.mpr hm
  exact ⟨⌊a*m⌋,(div_le_iff₀ hp).mpr (Int.floor_le _),
    (lt_div_iff₀ hp).mpr (by simp)⟩

end kGrid

/-!
## Discreteness and nilpotence on every exponent
-/

section kDiscrete

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
variable {n : ℕ} {P : Weyl K n M} {i : Fin n} (T : Filtration P i)

structure Grid (W : ℚ → Submodule K M) where
  m : ℕ
  positive : 0 < m
  next : ∀ j a, tick m j < a → W a ≤ W (tick m (j+1))

namespace Data
variable {T} (F : Data T)
include F

theorem integers : ∃ m : ℕ, 0 < m ∧ ∀ c ∈ F.spectral, IntegralAt m (c+1) := by
  obtain ⟨m,hm,h⟩ := denominators F.roots
  refine ⟨m,hm,?_⟩
  rintro c ⟨j,hj⟩
  obtain ⟨d,hd,rfl⟩ := F.range_values.mp hj
  obtain ⟨k,hk⟩ := h d hd
  exact ⟨k-j*m+m,by rw [add_mul,sub_mul,hk,one_mul]; push_cast; rfl⟩

variable [CharZero K]

def grid : Grid (V T) where
  m := F.integers.choose
  positive := F.integers.choose_spec.1
  next j a ha := F.gap (fun c hc h => by
    have hh := adjacent F.integers.choose_spec.1 (F.integers.choose_spec.2 c hc) (show _ < c+1 by linarith)
    linarith)

theorem nilpotent (a : ℚ) : ∃ (b : ℚ) (k : ℕ), a < b ∧
    MapsTo (factor (euler P i) (a-1)^k) (V T a) (V T b) := by
  obtain ⟨m,hm,hc⟩ := F.integers
  obtain ⟨j,hj,hk⟩ := covers hm a
  obtain ⟨k,he⟩ := F.nil (a := a) (b := tick m (j+1)) (fun c hd h => by
    have hh := adjacent hm (hc c hd) (show tick m j < c+1 by linarith)
    linarith)
  exact ⟨_,k,hk,he⟩
end Data

end kDiscrete

/-!
## Left V-filtration before imposing coherence
-/

section kPre

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
variable {n : ℕ} (P : Weyl K n M) (i : Fin n) (T : Filtration P i)

/-- Rational left specialization, before imposing coherence or positive division. -/
structure PreV where
  V : ℚ → Submodule K M
  decreasing : Antitone V
  exhaustive : ∀ v, ∃ a,v ∈ V a
  grid : Grid V
  action : ∀ (s : Symbol n) a, MapsTo (P.action s) (V a) (V (a+grade i s))
  nil : ∀ a v,v ∈ V a → ∃ (b : ℚ) (k : ℕ), a < b ∧ (factor (euler P i) (a-1)^k) v ∈ V b

variable {P i T}
def Data.normalize [CharZero K] (F : Data T) : PreV P i where
  V := V T
  decreasing := anti T
  exhaustive := F.belongs
  grid := F.grid
  action := actV T
  nil a v hv := by
    obtain ⟨b,k,hb,h⟩ := F.nilpotent a
    exact ⟨b,k,hb,h hv⟩

namespace PreV
variable (A : PreV P i)

theorem x (a : ℚ) : MapsTo (P.x i) (A.V a) (A.V (a+1)) := by
  simpa [grade,Weyl.action] using A.action (.inl i) a

theorem d (a : ℚ) : MapsTo (P.d i) (A.V a) (A.V (a-1)) := by
  simpa [grade,Weyl.action,sub_eq_add_neg] using A.action (.inr i) a

theorem stable (a : ℚ) : Stable (euler P i) (A.V a) := by
  intro _ hv
  have hh := A.x _ (A.d a hv)
  rwa [sub_add_cancel] at hh
end PreV

end kPre

end
end SharpPeriods.SpecializationRoots
