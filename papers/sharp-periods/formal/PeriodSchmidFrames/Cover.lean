module

public import PeriodHodgeSystem.Variation
public import PeriodSchmidCoordinates.Theorem

@[expose] public section

/-!
# Positive power covers in the horizontal cohomology frame
-/

noncomputable section

namespace SharpPeriods.SchmidFrames

open Set Function Matrix Filter
open Exponential (Mat)
open Hodge (Vec upper CoverFrame)
open scoped Classical ComplexOrder Matrix.Norms.Operator Topology
set_option autoImplicit false

variable {X : Type*} {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {R : ℕ} {M : Mat R} (Y : CoverFrame V M)


theorem plus {z : ℂ} (h : z∈upper) (e : ℕ) : z+e∈upper := by simpa [upper] using h
theorem scale {z : ℂ} (h : z∈upper) {e : ℕ} (p : 0<e) : (e:ℂ)*z∈upper := by
  simpa [upper] using mul_pos (show (0:ℝ)<e by exact_mod_cast p) h

theorem step {z : ℂ} (h : z∈upper) (e : ℕ) :
    Y.p (z+e)=Y.p z ∧ ∀ v,HEq (Y.b (z+e) (M^e *ᵥ v)) (Y.b z v) := by
  induction e with
  | zero => rw [Nat.cast_zero,add_zero];simp
  | succ e ih =>
    rw [Nat.cast_succ,← add_assoc,pow_succ']
    refine ⟨(Y.periodic _ (plus h e)).trans ih.1,fun v => ?_⟩
    rw [← mulVec_mulVec]
    exact (Y.shift _ (plus h e) _).trans (ih.2 v)

def ramify {e : ℕ} (h : 0<e) : CoverFrame V (M^e) where
  p z := Y.p (e*z)
  b z := Y.b (e*z)
  periodic z hz := by rw [mul_add,mul_one];exact (step Y (scale hz h) e).1
  shift z hz v := by rw [mul_add,mul_one];exact (step Y (scale hz h) e).2 v

theorem flat [TopologicalSpace X] {A : Hodge.Germs V} (t : Y.Flat A) {e : ℕ} (h : 0<e) :
    (ramify Y h).Flat A := by
  intro z hz v
  obtain ⟨s,u,w⟩ := t _ (scale hz h) v
  exact ⟨s,u,(continuousAt_const.mul continuousAt_id).eventually w⟩


end SharpPeriods.SchmidFrames
