module

public import PeriodSmoothCover.Jacobian

@[expose] public section

/-!
# Convergence on an affine variety and on its principal opens
-/

noncomputable section

open Set Filter Function MvPolynomial
open scoped Classical Topology SharpPeriods.AffineRings

namespace SharpPeriods.SmoothCover

variable {A B E : Type} [CommRing A] [CommRing B] [CommRing E]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ E]

variable {I : Type*} {l : Filter I} {s : I → Point A} {p : Point A}

theorem lim_iff : Tendsto s l (𝓝 p) ↔ ∀ a, Tendsto (fun i => s i a) l (𝓝 (p a)) := by
  rw [show 𝓝 p = comap (fun f : Point A => (f : A → ℂ)) (𝓝 (p : A → ℂ)) from nhds_induced _ _,
    tendsto_comap_iff,tendsto_pi_nhds]
  rfl

def converging (s : I → Point A) (l : Filter I) (p : Point A) : Subalgebra ℂ A where
  carrier := {b | Tendsto (fun i => s i b) l (𝓝 (p b))}
  zero_mem' := by simp [tendsto_const_nhds]
  one_mem' := by simp [tendsto_const_nhds]
  add_mem' ha hb := by simpa using ha.add hb
  mul_mem' ha hb := by simpa using ha.mul hb
  algebraMap_mem' _ := by simp [tendsto_const_nhds]

theorem lim_eval {n : ℕ} {w : I → Vec n} {v : Vec n} (h : Tendsto w l (𝓝 v)) :
    Tendsto (fun i => (aeval (w i) : Point (Poly n))) l (𝓝 (aeval v)) := by
  apply lim_iff.mpr
  exact fun a => ((a.continuous_eval).tendsto _).comp h

def lift (b : A) (p : Point A) (h : p b ≠ 0) : Point (Localization.Away b) :=
  IsLocalization.Away.liftAlgHom b (isUnit_iff_ne_zero.mpr h)

theorem lift_map (b : A) (p : Point A) (h : p b ≠ 0) : (lift b p h).comp (away b) = p :=
  AlgHom.ext fun a => IsLocalization.Away.lift_eq b (isUnit_iff_ne_zero.mpr h) a

theorem lim_away (b : A) (s : I → Point (Localization.Away b)) (p : Point (Localization.Away b))
    (h : Tendsto (fun i => (s i).comp (away b)) l (𝓝 (p.comp (away b)))) : Tendsto s l (𝓝 p) := by
  apply lim_iff.mpr
  intro a
  obtain ⟨⟨c,d⟩,he⟩ := IsLocalization.surj (Submonoid.powers b) a
  change a * away b d = away b c at he
  have hd (y : Point (Localization.Away b)) : y (away b d) ≠ 0 :=
    ((IsLocalization.map_units (Localization.Away b) d).map y).ne_zero
  have hv (y : Point (Localization.Away b)) : y a = y (away b c) / y (away b d) :=
    (eq_div_iff (hd y)).mpr (by rw [← map_mul,he])
  simp only [hv]
  exact (lim_iff.mp h c).div (lim_iff.mp h d) (hd p)

end SharpPeriods.SmoothCover
