module

public import PeriodPuncturePeriods.Cut

@[expose] public section

/-!
# A positively oriented circle separating one pole
-/

noncomputable section

namespace SharpPeriods.PuncturePeriods

open Set Function unitInterval PathCocycles MarkedLine
open scoped Topology
set_option autoImplicit false

variable {n : ℕ} {a : Fin n → ℂ} {G : Type} [AddCommGroup G]


open Filter
abbrev turn : ℂ := 2*(Real.pi:ℂ)*Complex.I
theorem turn_ne : turn≠0 := by simp [turn,Real.pi_ne_zero]

def phase (t : I) : ℂ := Complex.exp ((t.val:ℂ)*turn)

@[simp] theorem phase_origin : phase 0=1 := by simp [phase]
@[simp] theorem phase_end : phase 1=1 := by simp [phase,turn,Complex.exp_two_pi_mul_I]
@[simp] theorem phase_norm (t : I) : ‖phase t‖=1 := by simp [phase,turn,Complex.norm_exp,Complex.mul_re]
theorem phase_cont : Continuous phase := by unfold phase;fun_prop

structure Radius (a : Fin n → ℂ) (i : Fin n) where
  r : ℝ
  positive : 0<r
  bound : ∀ j,j≠i → r < dist (a j) (a i)

theorem radius (a : Fin n → ℂ) (h : Injective a) (i : Fin n) {e : ℝ} (p : 0<e) :
    ∃ s : Radius a i,s.r<e := by
  have b : ∀ᶠ r in 𝓝 (0:ℝ),∀ j,j≠i → r<dist (a j) (a i) := by
    apply eventually_all.mpr
    intro j
    by_cases u : j=i
    · exact .of_forall fun _ g => (g u).elim
    exact (eventually_lt_nhds (dist_pos.mpr (h.ne u))).mono fun _ v _ => v
  obtain ⟨t,ht,ht'⟩ := Metric.mem_nhds_iff.mp b
  obtain ⟨r,h₀,hr⟩ := exists_between (lt_min p ht)
  have y : r∈Metric.ball 0 t := by simpa [abs_of_pos h₀] using lt_of_lt_of_le hr (min_le_right _ _)
  exact ⟨⟨r,h₀,ht' y⟩,lt_of_lt_of_le hr (min_le_left _ _)⟩

namespace Radius
variable {i : Fin n} (s : Radius a i)

def point (t : I) : ℂ := a i+(s.r:ℂ)*phase t

theorem distance (t : I) : dist (s.point t) (a i)=s.r := by
  simp [point,dist_eq_norm,abs_of_pos s.positive]

theorem avoids (t : I) : s.point t∈domain a := by
  intro j h
  have e := s.distance t
  rw [h] at e
  by_cases u : j=i
  · rw [u,dist_self] at e
    exact s.positive.ne e
  exact (s.bound j u).ne' e

def loop : Arc (Line a) :=
  ⟨fun t => ⟨s.point t,s.avoids t⟩,(continuous_const.add (continuous_const.mul phase_cont)).subtype_mk _⟩

theorem returns : s.loop 1=s.loop 0 := Subtype.ext (by change s.point 1=s.point 0;simp [point])

end Radius


end SharpPeriods.PuncturePeriods
