module

public import PeriodRelativeBettiMotion.Level

@[expose] public section

/-!
# Ambient isotopy extension for finite configurations with collisions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Motion

open Set Filter unitInterval
open scoped Topology Classical

variable {B : Type} [MetricSpace B] (A : B × I → Config) (F : Action (B × I) ℂ)

def residual (p : B × I) := (A p).image (F.e p).symm

theorem residual_card (p : B × I) : (residual A F p).card = (A p).card :=
  Finset.card_image_of_injective _ (F.e p).symm.injective

theorem residual_count (b : B) : count (residual A F) b = count A b := residual_card _ _ _

theorem restore (p : B × I) : (residual A F p).image (F.e p) = A p := by
  rw [residual,Finset.image_image]
  simp

def Lifts (k : ℕ) := (∀ b, F.e (b,0) = Equiv.refl ℂ) ∧
  ∀ b, count A b < k → ∀ t, (A (b,0)).image (F.e (b,t)) = A (b,t)

variable (h : Tracks A) (hc : ConstantCount A)

include h hc in
theorem next_lift (k : ℕ) (hf : Lifts A F k) : ∃ G, Lifts A G (k+1) := by
  let D := residual A F
  have hd : Tracks D := h.image F.reverse
  have he : ConstantCount D := fun b t => (residual_card _ _ _).trans ((hc b t).trans (residual_count _ _ _).symm)
  have h₀ (b) : D (b,0) = A (b,0) := by simp [D,residual,hf.1 b]
  have hs : Still D k := by
    intro b hb t
    rw [h₀]
    change (A (b,t)).image (F.e (b,t)).symm = A (b,0)
    rw [← hf.2 b ((residual_count A F b).ge.trans_lt hb) t,Finset.image_image]
    simp
  let G := level D k hd he hs
  refine ⟨G.trans F,?_,?_⟩
  · intro b
    change (move D k hd (b,0)).trans (F.e (b,0)) = _
    rw [move_zero,hf.1]
    rfl
  · intro b hb t
    have hv : count D b ≤ k := (residual_count _ _ _).le.trans (Nat.lt_succ_iff.mp hb)
    change (A (b,0)).image ((F.e (b,t)) ∘ (G.e (b,t))) = _
    rw [← Finset.image_image,← h₀,show (D (b,0)).image (G.e (b,t)) = D (b,t) from
      level_match D k hd he hs hv t]
    exact restore A F _

include h hc in
theorem lifts (k : ℕ) : ∃ F, Lifts A F k := by
  induction k with
  | zero => exact ⟨Action.id,fun _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨F,hf⟩ := ih
    exact next_lift A F h hc k hf

include h hc in
/-- Joint continuity includes the inverse maps. The count may
drop in the transverse parameter, and it need only be constant
along each individual time interval. -/
theorem extend (n : ℕ) (hn : ∀ b, count A b ≤ n) : ∃ F : Action (B × I) ℂ,
    (∀ b, F.e (b,0) = Equiv.refl ℂ) ∧ ∀ b t, (A (b,0)).image (F.e (b,t)) = A (b,t) := by
  obtain ⟨F,h₀,hF⟩ := lifts A h hc (n+1)
  exact ⟨F,h₀,fun b => hF b (Nat.lt_succ_of_le (hn b))⟩

end SharpPeriods.RelativeBetti.Motion
