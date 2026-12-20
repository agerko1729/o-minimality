module

public import PeriodKashiwaraLimit.Quotient

@[expose] public section

/-!
# The mixed limit theorem and strict compatibility of the three filtrations
-/

noncomputable section

namespace SharpPeriods.KashiwaraLimit

open Set Function DeligneGeometry
open Deligne (Flags)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V]


variable {X : Flags V} {M : ℤ → Submodule ℂ V} {N : Module.End ℂ V}
open AdmissibleWeights (Chain)
open RelativeMonodromy (Relative)
variable {l : ℕ} {W : Fin (l+1) → Submodule ℂ V} {c : Fin l → ℤ}
  (t : Chain N W c) (m : Relative N W c M)

def Result (X : Flags V) (W : Fin (l+1) → Submodule ℂ V) (M : ℤ → Submodule ℂ V) :=
  (∀ k,Opposed X M k) ∧ (∀ j k,Opposed X (restrict M (W j)) k) ∧
  ∀ i j,i≤j → ∀ k,Lifts X M (W i) (W j) k ∧ Opposed (flags X (W i) (W j)) (grade M (W i) (W j)) k

include t m
/-- Opposition on the limiting weight grades suffices. No compatibility
of the three filtrations on the entire space is assumed. -/
theorem criterion (f : Horizontal X N) : Graded X W M ↔ Result X W M := by
  constructor
  · intro b
    have g := on_weight t m f b
    exact ⟨complete t m f b,g,fun _ _ i k =>
      ⟨restrict_lifts m.monotone (t.weights i) (g _) (g _) m.last k,
        graded m.monotone (t.weights i) (g _) (g _) m.last k⟩⟩
  exact fun b i k => (b.2.2 _ _ (Fin.castSucc_le_succ i) k).2

theorem layers (f : Horizontal X N) : Graded X W M ↔ ∀ j k,Opposed X (restrict M (W j)) k :=
  ⟨on_weight t m f,fun g i k => graded m.monotone (t.weights (Fin.castSucc_le_succ i)) (g _) (g _) m.last k⟩

omit t m

def Claims : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {l : ℕ} {W : Fin (l+1) → Submodule ℂ V}
    {c : Fin l → ℤ} {M : ℤ → Submodule ℂ V} {N : Module.End ℂ V} {X : Flags V},
    Chain N W c → Relative N W c M → Horizontal X N →
      (Graded X W M ↔ Result X W M) ∧ (Graded X W M ↔ ∀ i k,Opposed X (restrict M (W i)) k)

theorem verified : Claims := fun t m f => ⟨criterion t m f,layers t m f⟩


end SharpPeriods.KashiwaraLimit
