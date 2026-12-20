module

public import PeriodSpecialization.Graph

@[expose] public section

/-!
# Positive shift strictness from the graded pieces of the weight filtration
-/

namespace SharpPeriods.Specialization

open SharpPeriods.Lattice Nearby Submodule Function

set_option autoImplicit false

noncomputable section

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]

/-- Representatives in W_{k+1} of the image of a filtration step
in W_{k+1}/W_k. -/
def imageWeight (W : ℕ → Submodule R N) (k : ℕ) (P : Submodule R N) :=
  (P ⊓ W (k+1)) ⊔ W k

/-- The part of three-filtration compatibility needed for strict
multiplication by the local equation. The weights are translated
so that the bottom nonzero weight has index at least one. -/
structure Weights (t : N →ₗ[R] N) (F : ℤ → Submodule R N) (V : ℚ → Submodule R N) where
  W : ℕ → Submodule R N
  bottom : W 0 = ⊥
  increasing : Monotone W
  exhaustive : ∀ p, ∀ x ∈ F p, ∃ k, x ∈ W k
  stable : ∀ k, Set.MapsTo t (W k) (W k)
  compatible : ∀ k p a, imageWeight W k (F p) ⊓ imageWeight W k (V a) ≤
    imageWeight W k (F p ⊓ V a)
  pure : ∀ k p a, 0 < a →
    imageWeight W k (F p) ⊓ imageWeight W k (V (a+1)) ≤
    (imageWeight W k (F p) ⊓ imageWeight W k (V a)).map t ⊔ W k

namespace Weights
variable {t : N →ₗ[R] N} {F : ℤ → Submodule R N} {V : ℚ → Submodule R N} (B : Weights t F V)
  (hf : ∀ p, Set.MapsTo t (F p) (F p)) (hv : ∀ a, Set.MapsTo t (V a) (V (a+1)))

include hf hv in
theorem lift (p : ℤ) {a : ℚ} (ha : 0 < a) (k : ℕ) :
    (F p ⊓ V (a+1)) ⊓ B.W k ≤ ((F p ⊓ V a) ⊓ B.W k).map t := by
  induction k with
  | zero => rw [B.bottom,inf_bot_eq,inf_bot_eq]; exact bot_le
  | succ k ih =>
    rintro x ⟨⟨hx,hv'⟩,hw⟩
    have hn := B.pure k p a ha
      ⟨Submodule.mem_sup_left ⟨hx,hw⟩,Submodule.mem_sup_left ⟨hv',hw⟩⟩
    obtain ⟨_,⟨y,hy,rfl⟩,z,hz,he⟩ := Submodule.mem_sup.mp hn
    obtain ⟨w,hw',u,hu,rfl⟩ := Submodule.mem_sup.mp (B.compatible k p a hy)
    have hr : x - t w ∈ B.W k := by
      rw [← he,map_add,add_assoc,add_sub_cancel_left]
      exact (B.W k).add_mem (B.stable k hu) hz
    obtain ⟨v,hh,eq⟩ := ih ⟨⟨(F p).sub_mem hx (hf p hw'.1.1),
      (V (a+1)).sub_mem hv' (hv a hw'.1.2)⟩,hr⟩
    refine ⟨v+w,Submodule.add_mem _ ⟨hh.1,B.increasing (Nat.le_succ k) hh.2⟩ hw',?_⟩
    rw [map_add,eq,sub_add_cancel]

include B hf hv in
theorem strict (p : ℤ) {a : ℚ} (ha : 0 < a) :
    F p ⊓ V (a+1) ≤ (F p ⊓ V a).map t := by
  intro x hx
  obtain ⟨k,hk⟩ := B.exhaustive p x hx.1
  exact map_mono inf_le_left (B.lift hf hv p ha k ⟨hx,hk⟩)

end Weights

theorem Graph.mixed {E : EulerOp R N} (G : Graph E)
    (B : Weights (Jets.target E.t) (Jets.order G.H) G.V) : G.Admissible :=
  fun p _ h => B.strict (Jets.target_order G.H E.t) G.shift p h

end
end SharpPeriods.Specialization
