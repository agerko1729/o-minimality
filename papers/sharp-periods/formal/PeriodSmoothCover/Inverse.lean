module

public import PeriodSmoothCover.Face

@[expose] public section

/-!
# Recovering convergent sequences from local implicit coordinates
-/

noncomputable section

open Set Filter Function MvPolynomial
open scoped Classical Topology SharpPeriods.AffineRings

namespace SharpPeriods.SmoothCover

namespace Face
open AlgebraicChart
variable {n a : ℕ} (V : Affine n a) (J : Finset (Fin n))

theorem mask_lim : Tendsto (mask J) (𝓝 0) (𝓝 0) := by
  have h : Continuous (mask J) := continuous_pi fun i => by
    by_cases hi : i ∈ J <;> simp [mask,hi] <;> fun_prop
  have he : mask J 0 = 0 := by ext; simp [mask]
  simpa only [he] using h.tendsto 0

theorem undo {p : Vec (n+a)} (hp : p ∈ V.part) {v : Vec n → Vec (n+a)} (hv : ContinuousAt v 0)
    (he : v 0 = p) (hu : ∀ᶠ t in 𝓝 0, v t ∈ V.part ∧ V.u (v t) = V.u p + t) :
    ∀ᶠ y in 𝓝 p, y ∈ V.part → v (V.u y - V.u p) = y := by
  let f := evaluate V.eqs
  let δ := fderiv ℂ f p
  have hin : Injective δ.toLinearMap := (Alteration.matrix_inj _ _).mp (V.nonsingular p hp.1)
  let e := ContinuousLinearEquiv.ofBijective δ (LinearMap.ker_eq_bot.mpr hin)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hin))
  have hs : HasStrictFDerivAt f (e : _ →L[ℂ] _) p := (evaluate_analytic _ _).hasStrictFDerivAt
  have ht : Tendsto (fun y => V.u y - V.u p) (𝓝 p) (𝓝 0) := by
    simpa using ((continuous_pi V.u_continuous).tendsto p).sub_const (V.u p)
  have hw : Tendsto (fun y => v (V.u y - V.u p)) (𝓝 p) (𝓝 p) := (he ▸ hv.tendsto).comp ht
  have hl := hs.eventually_left_inverse
  filter_upwards [hl,hw.eventually hl,ht.eventually hu] with y h₁ h₂ h₃ hy
  have eq : f (v (V.u y - V.u p)) = f y := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact congrFun (h₃.2.trans (add_sub_cancel ..)) i
    · exact (h₃.1.2 i).trans (hy.2 i).symm
  rw [eq,h₁] at h₂
  exact h₂.symm

end Face

end SharpPeriods.SmoothCover
