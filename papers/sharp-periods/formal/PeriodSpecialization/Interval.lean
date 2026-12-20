module

public import PeriodSpecialization.Nilpotence

@[expose] public section

/-!
# Strict rational specialization produces a full logarithmic lattice
-/

namespace SharpPeriods.Specialization

open SharpPeriods.Lattice Nearby Submodule Function


set_option autoImplicit false

noncomputable section

/-!
## The positive interval of the left-module filtration
-/

section Window

/-- The left-module convention starts the interval immediately after zero. -/
def index (m j : ℕ) : ℚ := (j+1) / m

theorem index_pos {m : ℕ} (hm : 0 < m) (j : ℕ) : 0 < index m j := by
  exact div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one) (Nat.cast_pos.mpr hm)

theorem index_mono (m : ℕ) : Monotone (index m) := by
  intro a b h
  exact div_le_div_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr h) 1) (Nat.cast_nonneg _)

theorem index_add {m : ℕ} (hm : 0 < m) (j : ℕ) : index m (j+m) = index m j + 1 := by
  have hn : (m:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [index,Nat.cast_add,add_right_comm (j:ℚ) (m:ℚ) 1,add_div,
    div_self hn]

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]

/-- The discrete jumps on (0,1] of a rational V-filtration. Its
next step at α is V^{>α}. -/
structure Discrete (V : ℚ → Submodule R N) where
  m : ℕ
  positive : 0 < m
  next : ∀ j, j < m → ∀ b, index m j < b → V b ≤ V (index m (j+1))

/-- Positive rational specialization on the original stalk. The
Euler operator is t∂ₜ and the convention for the grading uses ∂ₜt. -/
structure Filtered (E : EulerOp R N) extends Strict E.t N where
  jumps : Discrete V
  stable : ∀ a, E.Stable (V a)
  nil : ∀ a x, x ∈ V a → ∃ (k : ℕ) (b : ℚ), a < b ∧ (E.step (a-1))^[k] x ∈ V b

variable {M : Type*} [AddCommGroup M] [Module R M] {E : EulerOp R N} {D : EulerOp R M}
  {f : N →ₗ[R] M} (S : Filtered E) (h : Morphism E D f)

namespace Filtered

def piece (j : ℕ) (f : N →ₗ[R] M) := (S.V (index S.jumps.m j)).map f

theorem antitone : Antitone (fun j => S.piece j f) :=
  fun _ _ hj => map_mono (S.decreasing (index_mono _ hj))

include h in
theorem preserved (j : ℕ) : D.Stable (S.piece j f) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,S.stable _ hx,h.op x⟩

include h in
theorem shift_piece (j : ℕ) : S.piece (j+S.jumps.m) f = lower (S.piece j f) D.t := by
  unfold piece
  rw [index_add S.jumps.positive,← h.t,S.toStrict.image_shift (index_pos S.jumps.positive j)]

include h in
theorem local_nil {j : ℕ} (hj : j < S.jumps.m) (x : M) (hx : x ∈ S.piece j f) :
    ∃ k : ℕ, (D.step (index S.jumps.m j - 1))^[k] x ∈ S.piece (j+1) f := by
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨k,b,hb,hk⟩ := S.nil _ y hy
  refine ⟨k,_,S.jumps.next j hj b hb hk,?_⟩
  rw [← run_replicate,← run_replicate,h.run]

end Filtered

end Window

/-!
## Strict rational specialization produces a full logarithmic lattice
-/

section Regular

variable {R N M : Type*} [CommRing R] [IsNoetherianRing R]
  [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
  {E : EulerOp R N} {D : EulerOp R M} {f : N →ₗ[R] M}

namespace Filtered

variable (S : Filtered E) (h : Morphism E D f) (hp : Puncture D.t f)
  (hr : FiniteOn D.t M) (hd : Residual D)

include h hp hr in
theorem finite_piece (j : ℕ) : (S.piece j f).FG :=
  S.toStrict.finite (h.t.symm ▸ hp) (h.t.symm ▸ hr) (index_pos S.jumps.positive j)

include h hp hr hd in
theorem bound (j : ℕ) : ∃ k : ℕ, j < S.jumps.m →
    Set.MapsTo ((D.step (index S.jumps.m j - 1))^[k]) (S.piece j f) (S.piece (j+1) f) := by
  by_cases hj : j < S.jumps.m
  · have hl : lower (S.piece j f) D.t ≤ S.piece (j+1) f := by
      rw [← S.shift_piece h]
      exact S.antitone (by omega)
    obtain ⟨k,hk⟩ := uniform_nilpotence (step_stable (S.preserved h j) _)
      (step_stable (S.preserved h (j+1)) _) (hd.scalar_mod _ hl)
      (S.finite_piece h hp hr j) (S.local_nil h hj)
    exact ⟨k,fun _ => hk⟩
  · exact ⟨0,fun h' => (hj h').elim⟩

/-- Build the lattice, its filtration and uniform residual annihilator
from the specialization of the boundary extension. -/
def interval : Nearby.Interval D where
  levels := S.jumps.m
  pieces j := S.piece j f
  finite := S.finite_piece h hp hr 0
  full := h.t ▸ S.toStrict.full_image (h.t.symm ▸ hp.dense) _
  stable j _ := S.preserved h j
  decreasing _ _ := S.antitone (Nat.le_succ _)
  shift := by simpa only [zero_add] using (S.shift_piece h 0).le
  exponent j := index S.jumps.m j - 1
  weight j := (S.bound h hp hr hd j).choose
  nilpotent j hj := (S.bound h hp hr hd j).choose_spec hj

include S h hp hr hd in
theorem regular : Nearby.Regular D := (S.interval h hp hr hd).regular

end Filtered

end Regular

end
end SharpPeriods.Specialization
