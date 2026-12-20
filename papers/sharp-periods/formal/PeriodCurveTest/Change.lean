module

public import PeriodNearby.Translates

@[expose] public section

/-!
# Residues after a ramified change of uniformizer
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open Nearby Submodule

variable {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]
  {D E : EulerOp S N} {P : Submodule S N} {e : ℕ}

/-- In a ramified extension, the ratio of logarithmic derivatives
need only agree with $1/e$ modulo the new uniformizer. -/
structure Change (D E : EulerOp S N) (e : ℕ) : Prop where
  positive : 0 < e
  parameter : ∃ u : Sˣ, E.t = (u : S) * D.t^e
  factor : ∃ c : S, D.t ∣ c - D.constants (e : ℚ)⁻¹ ∧ ∀ x, E.op x = c • D.op x

namespace Change

variable (h : Change D E e)

include h

theorem stable (g : D.Stable P) : E.Stable P := by
  obtain ⟨c,_,hc⟩ := h.factor
  exact fun x hx => by rw [hc]; exact P.smul_mem _ (g hx)

theorem step (g : D.Stable P) (b : ℚ) {x : N} (hx : x ∈ P) :
    E.step (b/e) x - D.constants (e : ℚ)⁻¹ • D.step b x ∈ lower P D.t := by
  obtain ⟨c,⟨v,hv⟩,hc⟩ := h.factor
  have he : E.constants = D.constants := Subsingleton.elim _ _
  rw [EulerOp.apply_step,EulerOp.apply_step,hc,he,div_eq_inv_mul,map_mul,
    smul_sub,smul_smul,sub_sub_sub_cancel_right,← sub_smul,hv,mul_smul]
  exact lower_mem _ _ (P.smul_mem _ (g hx))

theorem run (g : D.Stable P) (q : List ℚ) {x : N} (hx : x ∈ P) :
    E.run (q.map (· / (e : ℚ))) x - D.constants ((e : ℚ)⁻¹ ^ q.length) • D.run q x ∈ lower P D.t := by
  induction q generalizing x with
  | nil => simp [EulerOp.run]
  | cons b q ih =>
    have u := ih (E.step_mem (h.stable g) (b/e) hx)
    have v := (lower P D.t).smul_mem (D.constants ((e : ℚ)⁻¹ ^ q.length))
      (D.run_mem (D.lower_stable g) q (h.step g b hx))
    rw [map_sub,run_constant,smul_sub,smul_smul,← map_mul,← pow_succ] at v
    have w := (lower P D.t).add_mem u v
    rw [sub_add_sub_cancel] at w
    exact w

theorem factors {q : List ℚ} (g : D.Tame P q) {x : N} (hx : x ∈ P) :
    E.run (q.map (· / (e : ℚ))) x ∈ lower P D.t := by
  have u := h.run g.stable q hx
  have v := (lower P D.t).smul_mem (D.constants ((e : ℚ)⁻¹ ^ q.length)) (g.factors hx)
  have w := (lower P D.t).add_mem u v
  rwa [sub_add_cancel] at w

theorem layers {q : List ℚ} (g : D.Tame P q) {x : N} (hx : x ∈ P) (j : ℕ) :
    E.run ((translates q j).map (· / (e : ℚ))) x ∈ lower P (D.t^j) := by
  induction j with
  | zero => exact ⟨x,hx,by change D.t^0 • x = x; simp⟩
  | succ j ih =>
    rw [translates,List.map_append,EulerOp.run_append]
    have u := h.factors (tame_shift g j) ih
    have v : lower (lower P (D.t^j)) D.t = lower P (D.t^(j+1)) := by
      simpa only [pow_one] using lower_pow P D.t j 1
    rwa [v] at u

theorem tame {q : List ℚ} (g : D.Tame P q) :
    E.Tame P ((translates q e).map (· / (e : ℚ))) := by
  refine ⟨h.stable g.stable,fun x hx => ?_⟩
  obtain ⟨y,hy,he⟩ := h.layers g hx e
  obtain ⟨u,hu⟩ := h.parameter
  refine ⟨(↑u⁻¹:S) • y,P.smul_mem _ hy,?_⟩
  change E.t • (↑u⁻¹:S) • y = _
  rw [hu,smul_smul,mul_right_comm,Units.mul_inv,one_mul]
  exact he

theorem regular (g : Regular D) : Regular E := by
  obtain ⟨P,q,gp,hp,hq⟩ := g
  refine ⟨P,_,gp,?_,h.tame hq⟩
  obtain ⟨u,hu⟩ := h.parameter
  intro x
  obtain ⟨j,hj⟩ := hp x
  refine ⟨j,?_⟩
  rw [hu,mul_pow,← pow_mul,mul_smul]
  exact P.smul_mem _ (increase hj (Nat.le_mul_of_pos_left j h.positive))

end Change

end SharpPeriods.CurveTest
