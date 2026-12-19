module

public import PeriodCyclic.Projective

@[expose] public section

/-!
# Compactness of complex projective algebraic bases
-/

namespace SharpPeriods.Bundle

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

open SharpLN.LN MvPolynomial

variable {m : ℕ}

/-- A projective closed set in homogeneous coordinates. Taking
a larger projective space permits zero-dimensional examples. -/
structure Projective (m : ℕ) where
  equations : Set (Cyclic.P (m+2) ℂ)
  homogeneous : ∀ p ∈ equations, ∃ d, p.IsHomogeneous d

namespace Projective

variable (Y : Projective m)

def cone := {x : Cyclic.Point m | ∀ p ∈ Y.equations, eval x p = 0}

def space := Cyclic.project '' (Y.cone \ {0})

theorem closed : IsClosed Y.cone := by
  simp only [cone,ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_eq (continuous_eval _) continuous_const

theorem smul {x : Cyclic.Point m} (hx : x ∈ Y.cone) (a : ℂ) : a • x ∈ Y.cone := by
  intro p hp
  obtain ⟨d,hd⟩ := Y.homogeneous p hp
  rw [Cyclic.scaling hd,hx p hp,mul_zero]

theorem compact : IsCompact Y.space := by
  let S := Metric.sphere (0 : Cyclic.Point m) 1
  have hS {u : Cyclic.Point m} (hu : u ∈ S) : u ≠ 0 := by intro h; simp [S,h] at hu
  have he : Y.space = Cyclic.project '' (S ∩ Y.cone) := by
    ext x
    constructor
    · rintro ⟨u,⟨hu,hn⟩,rfl⟩
      let a := (‖u‖ : ℂ)⁻¹
      have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))
      refine ⟨a • u,⟨?_,Y.smul hu _⟩,Cyclic.project_smul _ ha u⟩
      rw [Metric.mem_sphere,dist_zero_right,norm_smul]
      simp [a,norm_ne_zero_iff.mpr (show u ≠ 0 from hn)]
    · rintro ⟨u,⟨hu,hf⟩,rfl⟩
      exact ⟨u,⟨hf,hS hu⟩,rfl⟩
  rw [he]
  exact ((isCompact_sphere 0 1).inter_right Y.closed).image_of_continuousOn
    (fun _ hx => (Cyclic.smooth_project (hS hx.1)).continuousAt.continuousWithinAt)

theorem pivot {x : Cyclic.Ambient m} (hx : x ∈ Y.space) : ∃ j, Cyclic.col j x j ≠ 0 := by
  obtain ⟨u,⟨_,hu⟩,rfl⟩ := hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (show u ≠ 0 from hu)
  refine ⟨j,?_⟩
  rw [Cyclic.col_project]
  exact mul_ne_zero (Cyclic.ratio_ne_zero hj) hj

theorem normal {x : Cyclic.Ambient m} (hx : x ∈ Y.space) {j : Fin (m+2)} (hj : Cyclic.col j x j ≠ 0) :
    Cyclic.normal j x ∈ Y.cone ∧ Cyclic.normal j x j = 1 ∧ Cyclic.project (Cyclic.normal j x) = x := by
  refine ⟨?_,Cyclic.normal_coord hj,?_⟩
  · obtain ⟨u,⟨hu,_⟩,rfl⟩ := hx
    rw [Cyclic.normal,Cyclic.col_project]
    exact Y.smul (Y.smul hu _) _
  · obtain ⟨u,_,rfl⟩ := hx
    rw [Cyclic.col_project] at hj
    have hi : u j ≠ 0 := right_ne_zero_of_mul hj
    rw [Cyclic.normal_project u hi,Cyclic.project_smul _ (inv_ne_zero hi)]

end Projective

end
end SharpPeriods.Bundle
