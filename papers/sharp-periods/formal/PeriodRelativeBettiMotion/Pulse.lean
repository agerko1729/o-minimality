module

public import PeriodRelativeBettiMotion.Peak
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Small Lipschitz displacements depending continuously on unordered configurations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Motion

open Set Filter
open scoped Topology Classical

abbrev Config := Finset ℂ

variable (S T : Config) (r : ℝ) (g : ℂ → ℝ) (z w : ℂ)

def cone (p : ℂ × ℂ) := min (g p.2 - g p.1) (r - dist p.1 p.2) - dist z p.1 / 16

def pulse := peak (S ×ˢ T) (cone r g z)

theorem pulse_nonneg : 0 ≤ pulse S T r g z := peak_nonneg _ _

theorem pulse_bound (h : 0 ≤ r) : pulse S T r g z ≤ r := by
  apply peak_le _ _ h
  intro p _
  unfold cone
  linarith [min_le_right (g p.2 - g p.1) (r - dist p.1 p.2),dist_nonneg (x := p.1) (y := p.2),
    dist_nonneg (x := z) (y := p.1)]

theorem pulse_support (h : ∀ a ∈ S, 16*r ≤ dist z a) : pulse S T r g z = 0 := by
  apply le_antisymm _ (pulse_nonneg _ _ _ _ _)
  refine peak_le _ _ le_rfl fun p hp => ?_
  unfold cone
  linarith [min_le_right (g p.2 - g p.1) (r - dist p.1 p.2),dist_nonneg (x := p.1) (y := p.2),
    h p.1 (Finset.mem_product.mp hp).1]

theorem pulse_lip : |pulse S T r g z - pulse S T r g w| ≤ dist z w / 16 := by
  refine peak_diff _ _ _ (div_nonneg dist_nonneg (by norm_num)) fun p _ => ?_
  have h := abs_le.mp (abs_dist_sub_le z w p.1)
  unfold cone
  rw [abs_le]
  constructor <;> linarith

/-- The subtraction of the same-source value makes a stationary
configuration act as the identity even before separation holds. -/
def axis := pulse S T r g z - pulse S T r (-g) z - (pulse S S r g z - pulse S S r (-g) z)

theorem axis_lip : |axis S T r g z - axis S T r g w| ≤ dist z w / 4 := by
  have h₁ := abs_le.mp (pulse_lip S T r g z w)
  have h₂ := abs_le.mp (pulse_lip S T r (-g) z w)
  have h₃ := abs_le.mp (pulse_lip S S r g z w)
  have h₄ := abs_le.mp (pulse_lip S S r (-g) z w)
  unfold axis
  rw [abs_le]
  constructor <;> linarith

theorem axis_bound (h : 0 ≤ r) : |axis S T r g z| ≤ 2*r := by
  have hh (A : Config) (f : ℂ → ℝ) : pulse S A r f z ∈ Icc 0 r :=
    ⟨pulse_nonneg _ _ _ _ _,pulse_bound _ _ _ _ _ h⟩
  obtain ⟨_,_⟩ := hh T g
  obtain ⟨_,_⟩ := hh T (-g)
  obtain ⟨_,_⟩ := hh S g
  obtain ⟨_,_⟩ := hh S (-g)
  unfold axis
  rw [abs_le]
  constructor <;> linarith

theorem axis_support (h : ∀ a ∈ S, 16*r ≤ dist z a) : axis S T r g z = 0 := by
  simp [axis,pulse_support S _ r _ z h]

variable {B : Type} [TopologicalSpace B] {P Q : B → Config} {R : B → ℝ} {v : B → ℂ}

theorem continuous_pulse (hs : Tracks P) (ht : Tracks Q) (hr : Continuous R)
    (hg : Continuous g) (hv : Continuous v) :
    Continuous (fun b => pulse (P b) (Q b) (R b) g (v b)) := by
  let f (p : B × (ℂ × ℂ)) := cone (R p.1) g (v p.1) p.2
  have hf : Continuous f := by unfold f cone; fun_prop
  exact (hs.prod ht).peak_continuous hf

theorem continuous_axis (hs : Tracks P) (ht : Tracks Q) (hr : Continuous R)
    (hg : Continuous g) (hv : Continuous v) :
    Continuous (fun b => axis (P b) (Q b) (R b) g (v b)) :=
  ((continuous_pulse g hs ht hr hg hv).sub (continuous_pulse (-g) hs ht hr hg.neg hv)).sub
    ((continuous_pulse g hs hs hr hg hv).sub (continuous_pulse (-g) hs hs hr hg.neg hv))

end SharpPeriods.RelativeBetti.Motion
