module

public import PeriodWeylKatz.Reduction

@[expose] public section

/-!
# Testing global nilpotence on any spanning set
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylKatz

open SharpPeriods.Lattice Descent Horizontal.Principal Arithmetic SpecializationCenter AlgebraicBundleGrowth

variable {L M : Type} [Field L] [AddCommGroup M] [Module L M] {n r : ℕ}
  {D : Calculus L (Fin n)} (B : Connection D M) (E : Descent.Basis L M r)

/-- The powers may depend on the prime. The integral model is
enlarged before the prime varies. -/
def Kills (i : Fin n) (k : ℕ → ℕ) (v : M) : Prop :=
  ∀ᶠ T in Spread.large L, Closed B E T → ∀ᶠ p : ℕ in atTop, p.Prime →
    Divided E T p ((B.op i)^[p * k p] v)

variable {B E} {i : Fin n} {k : ℕ → ℕ} {v w : M}

theorem Kills.zero : Kills B E i k 0 := by
  refine .of_forall fun T _ => .of_forall fun p _ b => ⟨0,T.zero_mem,?_⟩
  rw [B.eqn E i,map_zero,map_zero,Pi.zero_apply,mul_zero]

theorem Kills.add (h : Kills B E i k v) (g : Kills B E i k w) : Kills B E i k (v+w) := by
  filter_upwards [h,g] with T h g hT
  filter_upwards [h hT,g hT] with p h g hp b
  obtain ⟨x,hx,ex⟩ := h hp b
  obtain ⟨y,hy,ey⟩ := g hp b
  refine ⟨x+y,T.add_mem hx hy,?_⟩
  rw [B.eqn] at ex ey ⊢
  rw [map_add,map_add,Pi.add_apply,ex,ey,mul_add]

theorem Kills.smul (h : Kills B E i k v) {a : L} (ha : Detected D a) :
    Kills B E i k (a • v) := by
  obtain ⟨s,hs,he⟩ := ha
  have hg : ∀ᶠ T : Subring L in Spread.large L, s ⊆ T := ⟨s,hs,fun _ ht => ht⟩
  filter_upwards [h,hg,large_integral E v] with T h ht hv hT
  filter_upwards [h hT] with p h hp
  exact divided_mul hp i hT hv (h hp) ht he

variable {d : ℕ} [Algebra (FunctionField n) L]
  (F : Descent.Basis (FunctionField n) L d) (hD : Extends D ordinary)

include F hD in
theorem span {U : Set M} (h : ∀ v ∈ U, Kills B E i k v) (hv : v ∈ Submodule.span L U) :
    Kills B E i k v := by
  induction hv using Submodule.span_induction with
  | mem _ hu => exact h _ hu
  | zero => exact Kills.zero
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul a _ _ h₁ => exact h₁.smul (extension_detected F hD a)

include F hD in
theorem arithmetic (h : ∀ i, ∃ k, ∀ v, Kills B E i k v) : B.Arithmetic E := by
  choose k hk using h
  have he : ∀ᶠ T in Spread.large L, ∀ i a, Closed B E T →
      ∀ᶠ p : ℕ in atTop, p.Prime → Divided E T p ((B.op i)^[p*k i p] (vec E a)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun a => hk i (vec E a)
  obtain ⟨t,ht,hu⟩ := he
  let A := range (fun s : Fin n × Fin r × Fin r => B.matrix E s.1 s.2.1 s.2.2)
  obtain ⟨T,hT,hd,ha⟩ := stable_extension F hD (t ∪ A) (ht.union (finite_range _))
  have hs : Closed B E T := fun i => ⟨hd i,fun a b => ha (Or.inr ⟨(i,a,b),rfl⟩)⟩
  have hz : ∀ᶠ p : ℕ in atTop, ∀ i a, p.Prime → Divided E T p ((B.op i)^[p*k i p] (vec E a)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun a => hu T (fun _ hv => ha (Or.inl hv)) i a hs
  refine ⟨T,hT,?_⟩
  filter_upwards [hz] with p hp hh i
  exact ⟨k i p, fun a => hp i a hh⟩

end SharpPeriods.WeylKatz
