module
public import SignedQuestion

/-! Weighted analytic generators supported on small balls. -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.AnalyticLines
open Question FamilyQuestion Cyclicity
set_option autoImplicit false

abbrev Param (k : ℕ) := Fin k → ℝ
abbrev Point (k : ℕ) := Param k × Space
abbrev Coords (k : ℕ) := Fin (Module.finrank ℝ (Point k)) → ℝ

def coordinates (k : ℕ) : Point k ≃L[ℝ] Coords k :=
  (Module.finBasis ℝ (Point k)).equivFunL

variable {k m : ℕ}

def gap (c : Point k) (r : ℝ) (w : Point k) : ℝ :=
  r ^ 2 - (∑ i, (w.1 i - c.1 i)^2) - dot (w.2 - c.2) (w.2 - c.2)

structure Patch (k : ℕ) where
  center : Point k
  onSphere : center.2 ∈ sphere
  radius : ℝ
  pos : 0 < radius
  small : radius < 1
  lo : Coords k
  hi : Coords k
  inside : ∀ w, 0 ≤ gap center radius w → coordinates k w ∈ Icc lo hi
  V : Point k → Space
  analytic : AnalyticOnNhd ℝ V ((coordinates k) ⁻¹' Icc lo hi)
  tangent : ∀ w, w.2 ∈ sphere → dot w.2 (V w) = 0

def Patch.active (P : Patch k) : Set (Point k) := {w | 0 < gap P.center P.radius w}

def Patch.weight (P : Patch k) (w : Point k) : ℝ := (max 0 (gap P.center P.radius w))^2

def generators (P : Fin m → Patch k) (i : Fin m) (w : Point k) : Space :=
  (P i).weight w • (P i).V w

end Speissegger.AnalyticLines
