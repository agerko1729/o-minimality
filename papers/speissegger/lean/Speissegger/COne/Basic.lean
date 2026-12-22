module

public import Speissegger.Recovery.Partition

@[expose] public section

/-!
# Scalar rules on the analytic patches of a partially regular field

Extend the field by zero outside its open phase domain. Only points
with nonzero velocity require local regularity. Horizontal passages
are absent in a patch where the first velocity vanishes identically.
The index space and all auxiliary labels can be arbitrary.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open Hilbert16.Projection

namespace Speissegger.COne

set_option autoImplicit false

def Regular (V : Plane → Plane) := ∀ z, V z ≠ 0 → ContDiffAt ℝ 1 V z
def activeRegion (V : Plane → Plane) (D : Set Plane) := interior D ∩ {z | (V z).1 ≠ 0}

structure Partition {I : Type} (X : I → Plane → Plane) (P : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P] where
  count : ℕ
  set : Fin count × I → Set Plane
  presented : Presented set
  within : ∀ i a, set (i,a) ⊆ square a
  disjoint : ∀ a i j, i ≠ j → Disjoint (interior (set (i,a))) (interior (set (j,a)))
  cover : ∀ a x, x ∈ square a → ∃ i, x ∈ set (i,a)
  analytic : ∀ a i, AnalyticOnNhd ℝ (X a) (activeRegion (X a) (set (i,a)))
  size : ℕ
  value : I → P
  chart : Fin size → Terminal P
  fits : ∀ a i x y, Surface.Runs (X a) (activeRegion (X a) (set (i,a))) x y →
    ∃ U, activeRegion (X a) (set (i,a)) ⊆ U ∧ Fits chart (value a) (X a) U x y

def PresentedDirections {I : Type} (X : I → Plane → Plane) : Prop :=
  ∃ G : I → Set (Plane × Plane), Presented G ∧
    (∀ a, square a ⊆ Prod.fst '' G a) ∧
    ∀ a z, z ∈ G a → Geometry.agrees z.2 (X a z.1)

theorem active_open {V : Plane → Plane} (hV : Regular V) (D : Set Plane) : IsOpen (activeRegion V D) := by
  apply isOpen_interior.inter
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h : V x ≠ 0 := fun he => hx (congrArg Prod.fst he)
  exact (hV x h).continuousAt.fst.eventually_ne hx

end Speissegger.COne
