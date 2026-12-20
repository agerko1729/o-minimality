module

public import PeriodHodgeSystem.Symmetry

@[expose] public section

/-!
# Filtrations and polarizations on a fiber of arbitrary dimension
-/

noncomputable section

open Set Filter Matrix Module SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Hodge

open scoped Matrix.Norms.Operator ComplexOrder

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {l d : ℕ}

/-- The linear data on a mixed fiber. `step` is the inverse image,
inside a weight step, of the induced Hodge filtration on its quotient.
The form is only used on that weight step. -/
structure Filtered (V : Type*) [AddCommGroup V] [Module ℂ V] (l : ℕ) where
  W : Fin (l+1) → Submodule ℂ V
  first : W 0 = ⊥
  last : W (Fin.last l) = ⊤
  increasing : Monotone W
  step : Fin l → ℕ → Submodule ℂ V
  contains : ∀ i j, W i.castSucc ≤ step i j
  form : Fin l → V → V → ℂ
  descends : ∀ i a b c e, a ∈ W i.succ → b ∈ W i.succ →
    a - c ∈ W i.castSucc → b - e ∈ W i.castSucc → form i a b = form i c e

namespace Filtered

variable (L : Filtered V l) (i : Fin l)

abbrev BasisMod (s : Vec d →ₗ[ℂ] V) := Adapted (L.W i.castSucc) (L.W i.succ) s

/-- Gram matrix and orthogonal projections of one polarized pure
quotient, in a basis modulo the preceding weight. -/
structure Presentation (n : ℕ) (s : Vec d →ₗ[ℂ] V) where
  Q : Mat d
  P : ℕ → Mat d
  unit : IsUnit Q
  herm : Q.IsHermitian
  polarized : Polarized n Q P
  pairing : ∀ a b, gram Q a b = L.form i (s a) (s b)
  space : ∀ j ≤ n+1, ∀ v, P j *ᵥ v = v ↔ s v ∈ L.step i j

def Polarizable (depth : Fin l → ℕ) : Prop :=
  ∀ i d (s : Vec d →ₗ[ℂ] V), L.BasisMod i s → Nonempty (L.Presentation i (depth i) s)

theorem mem_iff {v w : V} (h : v - w ∈ L.W i.castSucc) (j : ℕ) :
    v ∈ L.step i j ↔ w ∈ L.step i j := by
  have e := L.contains i j h
  exact ⟨fun k => by simpa using (L.step i j).sub_mem k e,
    fun k => by simpa using (L.step i j).add_mem e k⟩

end Filtered

/-- Holomorphicity and Griffiths transversality of a family of
subspaces in flat coordinates. Each column of the local holomorphic
projector is a section of the step. -/
def HolomorphicStep (S : ℕ → ℂ → Vec d → Prop) (j : ℕ) (z : ℂ) : Prop :=
  ∃ R : ℂ → Mat d, AnalyticAt ℂ R z ∧
    (∀ᶠ w in 𝓝 z, R w * R w = R w ∧ ∀ v, R w *ᵥ v = v ↔ S (j+1) w v) ∧
    ∀ v, S j z (deriv R z *ᵥ v)

theorem HolomorphicStep.transverse {S : ℕ → ℂ → Vec d → Prop} {j : ℕ} {z : ℂ}
    (h : HolomorphicStep S j z) {P : ℕ → ℂ → Mat d}
    (h₁ : ∀ v, S j z v → P j z *ᵥ v = v)
    (h₂ : ∀ᶠ w in 𝓝 z, P (j+1) w * P (j+1) w = P (j+1) w ∧
      ∀ v, P (j+1) w *ᵥ v = v ↔ S (j+1) w v) : Transverse (P j) (P (j+1)) z := by
  obtain ⟨R, hr, he, hd⟩ := h
  refine ⟨R, hr, ?_, ?_⟩
  · filter_upwards [he, h₂] with w hw hw'
    exact same_image_iff hw'.1 hw.1 (fun v => (hw'.2 v).trans (hw.2 v).symm)
  · rw [← mul_assoc, fixed_matrix (fun v => h₁ _ (hd v))]

end SharpPeriods.Hodge
