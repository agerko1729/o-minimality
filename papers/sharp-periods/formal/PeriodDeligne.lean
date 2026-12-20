module

public import PeriodDeligne.Filtration
public import PeriodDeligne.Splice
public import PeriodDeligne.Real

@[expose] public section

/-! # Real structures, weight filtrations and the exact sequence of a weight step -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.Deligne
structure Claims : Prop where
  extension : ∀ {A B C D E : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]
    {X : Flags A} {Y : Flags B} {Z : Flags C} {U : Flags D} {V : Flags E}
    {a : A →ₗ[ℂ] B} {i : B →ₗ[ℂ] C} {r : C →ₗ[ℂ] D} {d : D →ₗ[ℂ] E}
    {W : ℕ → Submodule ℂ B} {W' : ℕ → Submodule ℂ C} {T : ℕ → Submodule ℂ E}
    {b : ℤ} {l : ℕ}, Flags.Left X Y Z a i W b l → Flags.Right Z U V r d T b l →
    r.ker = i.range → (∀ j ≤ l, W' j = (W j).map i) → W' (l+1) = ⊤ →
    Z.Mixed W' b (l+1)
  strictness : ∀ {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {X : Flags V} {Y : Flags U} {f : V →ₗ[ℂ] U} {W : ℕ → Submodule ℂ V} {T : ℕ → Submodule ℂ U}
    {b : ℤ} {l : ℕ}, X.Mixed W b l → Y.Mixed T b l → X.Maps Y f →
    (∀ i ≤ l, W i ≤ (T i).comap f) → X.Strict Y f ∧ ∀ i ≤ l, (W i).map f = T i ⊓ f.range
  independence : ∀ {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {X : Flags V} {Y : Flags U} {e : V ≃ₗ[ℂ] U} {W : ℕ → Submodule ℂ V} {T : ℕ → Submodule ℂ U}
    {b : ℤ} {l : ℕ}, X.Mixed W b l → Y.Mixed T b l → X.Maps Y e.toLinearMap →
    (∀ i ≤ l, W i ≤ (T i).comap e.toLinearMap) → X.Identifies Y e ∧
      ∀ i ≤ l, (W i).map e.toLinearMap = T i
  real : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {J : Conjugation V}
    {F : ℤ → Submodule ℂ V} {hf : Antitone F} (n : ℤ),
    (J.flags F hf).Pure n ↔
      ((∃ a,F a=⊤) ∧ (∃ a,F a=⊥)) ∧ ∀ p, IsCompl (F p) ((F (n+1-p)).comap J.bar)

theorem verified : Claims where
  extension := Flags.splice
  strictness := Flags.Mixed.strict
  independence := Flags.Mixed.identifies
  real := Conjugation.pure_iff

end SharpPeriods.Deligne
