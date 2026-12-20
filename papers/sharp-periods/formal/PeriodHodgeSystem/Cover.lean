module

public import PeriodHodgeSystem.Fibre
public import PeriodHodge.Translation
import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

/-!
# Trivializations on the universal cover and pointwise flat data
-/

noncomputable section

open Set Filter Matrix Module SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Hodge

theorem constant_on_upper {α : Type*} {f : ℂ → α}
    (h : ∀ z ∈ upper, ∀ᶠ w in 𝓝 z, f w = f z) {z w} (hz : z ∈ upper) (hw : w ∈ upper) :
    f z = f w := by
  let _ : PreconnectedSpace upper := isPreconnected_iff_preconnectedSpace.mp connected_upper
  have e : IsLocallyConstant (f ∘ (Subtype.val : upper → ℂ)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr
      (fun t => continuous_subtype_val.continuousAt.eventually (h t.val t.property))
  exact e.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨w, hw⟩

theorem shift_upper {z : ℂ} (hz : z ∈ upper) : z+1 ∈ upper := by simpa [upper] using hz

theorem i_upper : Complex.I ∈ upper := by simp [upper]

/-- A frame of the pulled-back cohomology. The deck action is
written on the coordinates of a class in this frame. -/
structure CoverFrame {X : Type*} (V : X → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {r : ℕ} (M : Mat r) where
  p : ℂ → X
  b : ∀ z, Vec r ≃ₗ[ℂ] V (p z)
  periodic : ∀ z ∈ upper, p (z+1) = p z
  shift : ∀ z ∈ upper, ∀ v, HEq (b (z+1) (M *ᵥ v)) (b z v)

variable {X : Type*} {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {l r : ℕ} {M : Mat r}

namespace CoverFrame

variable (Y : CoverFrame V M) {z : ℂ}

theorem shift_apply {α : Sort*} (f : ∀ x, V x → α) (hz : z ∈ upper) (v : Vec r) :
    f _ (Y.b (z+1) (M *ᵥ v)) = f _ (Y.b z v) := by
  have aux {x y : X} (h : x = y) {u : V x} {v : V y} (e : HEq u v) : f x u = f y v := by
    cases h
    rw [eq_of_heq e]
  exact aux (Y.periodic _ hz) (Y.shift _ hz v)

theorem shift_pair {α : Sort*} (f : ∀ x, V x → V x → α) (hz : z ∈ upper) (v w : Vec r) :
    f _ (Y.b (z+1) (M *ᵥ v)) (Y.b (z+1) (M *ᵥ w)) = f _ (Y.b z v) (Y.b z w) := by
  have aux {x y : X} (h : x = y) {u a : V x} {v b : V y} (e : HEq u v) (k : HEq a b) :
      f x u a = f y v b := by
    cases h
    rw [eq_of_heq e, eq_of_heq k]
  exact aux (Y.periodic _ hz) (Y.shift _ hz v) (Y.shift _ hz w)

def parallel (f : ∀ x, V x → Prop) : Prop :=
  ∀ z ∈ upper, ∀ v, ∀ᶠ w in 𝓝 z, f _ (Y.b w v) ↔ f _ (Y.b z v)

theorem same {f : ∀ x, V x → Prop} (h : Y.parallel f) {w : ℂ}
    (hz : z ∈ upper) (hw : w ∈ upper) (v : Vec r) : f _ (Y.b z v) ↔ f _ (Y.b w v) :=
  iff_of_eq (constant_on_upper (fun x hx => (h x hx v).mono (fun _ => propext)) hz hw)

theorem invariant {f : ∀ x, V x → Prop} (h : Y.parallel f) (hz : z ∈ upper) (v : Vec r) :
    f _ (Y.b z (M *ᵥ v)) ↔ f _ (Y.b z v) := by
  rw [Y.same h hz (shift_upper hz) (M *ᵥ v), Y.shift_apply f hz]

end CoverFrame

end SharpPeriods.Hodge
