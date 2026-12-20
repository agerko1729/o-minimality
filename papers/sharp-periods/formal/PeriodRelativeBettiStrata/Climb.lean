module

public import PeriodRelativeBettiStrata.Lower

@[expose] public section

/-!
# Lifting an ambient isotopy through a polynomial projection
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set unitInterval Motion
open scoped Classical AffineRings

variable {R B : Type} [CommRing R] [Algebra ℂ R] [MetricSpace B] {m : ℕ}
  (s : Finset (vars R (m+1))) (u : Space (m+1)) (hu : u 0 ≠ 0) (a : B × I → Pt R)
  (F : Action (B × I) (Space m)) (G : Action ((B × Space m) × I) ℂ)

def together := (F.triangular (G.reindex continuous_swap)).conjugate (plane u hu)

theorem together_at (b : B) (t : I) (y : Space m) (z : ℂ) :
    (together u hu F G).e (b,t) (slopes u (y,z)) = slopes u (F.e (b,t) y,G.e ((b,y),t) z) := by
  change plane u hu ((F.triangular (G.reindex continuous_swap)).e (b,t)
    ((plane u hu).symm (plane u hu (y,z)))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem together_zero (hF : ∀ b, F.e (b,0) = Equiv.refl _) (hG : ∀ b, G.e (b,0) = Equiv.refl _) (b : B) :
    (together u hu F G).e (b,0) = Equiv.refl _ := by
  refine Equiv.ext fun v => ?_
  obtain ⟨⟨y,z⟩,rfl⟩ := (plane u hu).surjective v
  change (together u hu F G).e (b,0) (slopes u (y,z)) = slopes u (y,z)
  rw [together_at,hF,hG]
  rfl

theorem together_eval (p : vars R (m+1)) (b : B) (t : I) (y : Space m) (z : ℂ) :
    (familyOf u a F p ((b,y),t)).eval (G.e ((b,y),t) z) =
      chart (a (b,t)) ((together u hu F G).e (b,t) (slopes u (y,z))) p := by
  rw [together_at]
  exact evaluate _ _ _ _ _

variable [Algebra.FiniteType ℂ R]

include hu in
theorem climb (ha : Continuous a) (hF : Moves (cuts s u) a F) (n : vars R (m+1) → ℕ)
    (hn : ∀ p ∈ s, ∀ q, (spec (a q) p).totalDegree = n p)
    (hd : ∀ p ∈ s, ∀ q, MvPolynomial.eval u (topPart (spec (a q) p)) ≠ 0) :
    ∃ H, Moves s a H := by
  let P := familyOf u a F
  have hh (p) (hp : p ∈ s) (q) : P p q ≠ 0 ∧ (P p q).natDegree = n p := by
    let r := unswap q
    have he := (leading (offset (F.e r.1 r.2)) u (spec (a r.1) p)).degree (hd p hp r.1)
    rw [← shear_spec,hn p hp r.1] at he
    exact he
  have he (p) (hp : p ∈ s) (q) := (hh p hp q).1
  obtain ⟨G,h₀,hG⟩ := polynomials s P n he (fun p hp q => (hh p hp q).2)
    (fun p _ j => continuous_coeff u a F ha p j) (constant_count s u a F hF he)
  let H := together u hu F G
  have hH := together_zero u hu F G hF.1 h₀
  refine ⟨H,hH,fun b t v p hp => ?_⟩
  obtain ⟨⟨y,z⟩,rfl⟩ := (plane u hu).surjective v
  have eq := hG p hp (b,y) t z
  have h₁ := together_eval u hu a F G p b 0 y z
  rw [h₀,hH,Equiv.refl_apply,Equiv.refl_apply] at h₁
  exact (iff_of_eq (congrArg (· = 0) h₁.symm)).trans
    (eq.trans (iff_of_eq (congrArg (· = 0) (together_eval u hu a F G p b t y z))))

end SharpPeriods.RelativeBetti.Strata
