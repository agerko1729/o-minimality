/- Copyright (c) 2026 Alex Gerko. Adapted from Hilbert16.Interior (SceneSteep, SceneRationalSlope)
   at b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2 under 0BSD.
   This version allows arbitrary indices and fields analytic on the square. -/
module

public import Speissegger.Scalar.High
public import Speissegger.Scalar.Tiny

@[expose] public section

/-! # A diverging annular slope with pure time gain gives rule H -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar
open Dulac Diagonal
variable {𝒱 : System} {U : Generic 𝒱.Index} (A : Sheet 𝒱 U)

namespace Split
open Hilbert16.Interior.Scene.Affine

theorem additive (hl : A.l = 0) (hk : A.k ≠ 0) (ht : Tendsto A.price U.tested (𝓝 0)) :
    Nonempty (High.Data 𝒱 U) := by
  obtain ⟨D⟩ : Nonempty (D₁ A) := Diagonal.correction _ _ (A.analytic.inv A.active) (inv_ne_zero A.active)
  obtain ⟨G⟩ := record A D hl hk ht
  have hs := A.smooth.mono fun _ h => h.2
  obtain ⟨b,H⟩ := ActionData.frame G A.swap.frame hs
  let s := High.normed (u A) (-A.k)
  let z := High.normed (β A) (-A.k)
  let a := fun p => slide s z (target A p) (-Real.log (G.k p))
  have he : ∀ᶠ x in U.tested, Affine.current s (r A) z (a x.1) (A.t x) (Real.log (G.w x)) =
      shift A D (current A x) := by
    filter_upwards [G.positive] with x hx
    exact (High.powers (u A) (r A) (β A) (target A x.1) (-A.k) G.active (G.k x.1) (A.t x) (time A D x) hx).trans
      (shifted A D x)
  have hr (i) : r A i ≠ 0 := by by_cases h : A.r i = 0 <;> simp [r,h]
  refine ⟨⟨A.t,G.w,b,H,(A.smooth.and (ActionData.jacobian G hs)).mono (fun _ h => ⟨h.1.1,h.2.1⟩),
    A.Q,A.n,A.n,a,s,r A,z,A.point,(shift_limit A D).congr' (he.mono fun _ h => h.symm),
    G.e,G.γ,G.pos,G.inv_limit,G.limit,(fun i => div_ne_zero (slow A i) G.active),hr,
    high A D G,analytic_high A D G,?_⟩⟩
  filter_upwards [he,high_motion A D G hl] with x he hm
  rw [he]
  exact hm

end Split

theorem Sheet.shallow (hl : A.l = 0) (hk : A.k ≠ 0) (ht : Tendsto A.price U.tested (𝓝 0)) : covered 𝒱 U :=
  (Split.additive A hl hk ht).some.covered

theorem Sheet.small (ht : Tendsto A.price U.tested (𝓝 0)) : covered 𝒱 U := by
  by_cases h : A.l = 0
  · by_cases h' : A.k = 0
    · exact A.flat_small h h' ht
    exact A.shallow h h' ht
  exact A.tiny h ht

theorem Sheet.steep (ht : Tendsto (fun x => (A.price x)⁻¹) U.tested (𝓝 0)) : covered 𝒱 U :=
  A.swap.small (ht.congr' (.of_forall fun x => (A.swap_price x).symm))

end Speissegger.Scalar
end

/-! # Only a nonzero rational limiting slope can require a further tilt -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar
open Dulac
variable {𝒱 : System} {U : Generic 𝒱.Index} (A : Sheet 𝒱 U)

/-- Only cancellation of a mixed rate at a nonzero rational slope
can leave an unresolved annular chart. -/
theorem Sheet.or_resonance : covered 𝒱 U ∨
    A.l = 0 ∧ A.k = 0 ∧ ∃ q : ℚ, q ≠ 0 ∧ Tendsto A.ratio U.tested (𝓝 (q:ℝ)) ∧
      ∃ i, A.r i ≠ 0 ∧ A.r i + A.β i*q = 0 := by
  rcases A.tracked.trichotomy A.price_pos with ht|ht|⟨s,hs,ht⟩
  · exact .inl (A.small ht)
  · exact .inl (A.steep ht)
  change Tendsto A.price U.tested (𝓝 s) at ht
  by_cases hk : A.k = 0
  swap
  · exact .inl (A.comparable hk hs ht)
  by_cases hl : A.l = 0
  swap
  · exact .inl (A.swap.comparable (neg_ne_zero.mpr hl) (inv_pos.mpr hs)
      ((ht.inv₀ hs.ne').congr' (.of_forall fun _ => (A.swap_price _).symm)))
  by_cases h : ∀ i, A.r i ≠ 0 → (A.r i:ℝ)+(A.β i:ℝ)*(A.f (A.point,0)*s) ≠ 0
  · exact .inl (A.flat hl hk ht h)
  push Not at h
  obtain ⟨i,hr,h⟩ := h
  have hb : A.β i ≠ 0 := by
    intro he
    simp [he,hr] at h
  let q := -A.r i / A.β i
  have he : (q:ℝ) = s*A.f (A.point,0) := by
    rw [show (q:ℝ) = -(A.r i:ℝ)/(A.β i:ℝ) by simp [q],div_eq_iff (show (A.β i:ℝ) ≠ 0 by exact_mod_cast hb)]
    linear_combination -h
  refine .inr ⟨hl,hk,q,div_ne_zero (neg_ne_zero.mpr hr) hb,he.symm ▸ ht.mul A.unit_limit,i,hr,?_⟩
  unfold q
  field_simp
  ring

theorem Sheet.or_rational : covered 𝒱 U ∨
    A.k = 0 ∧ ∃ q : ℚ, q ≠ 0 ∧ Tendsto A.ratio U.tested (𝓝 (q:ℝ)) := by
  rcases A.or_resonance with h | ⟨_, hk, q, hq, ht, _⟩
  · exact .inl h
  exact .inr ⟨hk, q, hq, ht⟩

theorem Sheet.slow (h : Tendsto A.ratio U.tested (𝓝 0)) : covered 𝒱 U := by
  rcases A.or_rational with h' | ⟨_, q, hq, ht⟩
  · exact h'
  have he := tendsto_nhds_unique (ht.mono_left U.tested_le) (h.mono_left U.tested_le)
  exact (hq (by exact_mod_cast he)).elim

end Speissegger.Scalar
end
