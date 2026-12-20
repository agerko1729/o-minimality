module

public import PeriodHodgeCoordinates.Taylor

@[expose] public section

/-!
# Analytic and algebraic orders agree in the smooth local ring
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R} {f : Pt R → ℂ}
variable {x : Pt R} (u : RationalSections.Local t x)

def image (a : R) (y : V n) := u.g (coords t x + y) a

theorem analytic (a : R) : AnalyticAt ℂ (image u a) 0 := by
  have h := u.analytic a
  rw [← add_zero (coords t x)] at h
  exact h.comp (f := fun y => coords t x + y) (analyticAt_const.add analyticAt_id)

theorem shift (b : V n) : Tendsto (fun y => b + y) (𝓝 0) (𝓝 b) := by
  have hc : Continuous (fun y : V n => b + y) := continuous_const.add continuous_id
  simpa using hc.tendsto 0

theorem in_coordinates (p : Poly n) :
    image u (realize x t p) =ᶠ[𝓝 0] fun y => MvPolynomial.eval y p := by
  have hc := shift (coords t x)
  filter_upwards [hc.eventually u.right] with z hz
  rw [image,realize,RationalEtale.value]
  have he : coords (center x t) (u.g (coords t x + z)) = z := by
    funext i
    change u.g _ (t i - algebraMap ℂ R _) = _
    rw [map_sub,AlgHom.commutes]
    change coords t _ i - coords t x i = z i
    rw [hz,Pi.add_apply,add_sub_cancel_left]
  rw [he]

theorem vanishes (k : ℕ) {a : R} (h : a ∈ m x ^ k) : Jet k (image u a) := by
  induction k generalizing a with
  | zero => exact Jet.bounded (analytic u a).continuousAt
  | succ k ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro v hv w hw
      have he : Jet 1 (image u w) := Jet.first (analytic u w) (by rw [image,add_zero,u.center]; exact hw)
      exact ((ih hv).multiply he).congr' (Eventually.of_forall fun _ => (map_mul _ _ _).symm) .rfl
    intro v w hv hw
    exact (hv.add hw).congr' (Eventually.of_forall fun _ => (map_add _ _ _).symm) .rfl

theorem detects [Algebra.Smooth ℂ R] {d : Fin n → Derivation ℂ R R} (ht : Variation.Coordinates t d)
    (k : ℕ) {a : R} (h : Jet k (image u a)) : a ∈ m x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨p,hp,_,he⟩ := initial x t ht k (ih h.lower)
    have hv := h.sub (vanishes u (k+1) he)
    have hq : Jet (k+1) (fun z => MvPolynomial.eval z p) := by
      refine hv.congr' ?_ .rfl
      filter_upwards [in_coordinates u p] with y hy
      unfold image at *
      rw [map_sub,sub_sub_cancel,hy]
    rwa [Jet.formal hp hq,map_zero,sub_zero] at he

end SharpPeriods.HodgeCoordinates
