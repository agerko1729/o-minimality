module

public import Speissegger.QuestionCourse

/-! # The planar cells of positive dimension in a cylindrical decomposition -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


def openInterval (I : Set ℝ) : Prop := IsOpen I ∧ I.OrdConnected ∧ I.Nonempty

/-- A missing bound is infinite. -/
def intervalAt (a b : Option (ℝ → ℝ)) (x : ℝ) : Set ℝ :=
  times (a.map fun f => f x) (b.map fun f => f x)

def strip (I : Set ℝ) (a b : Option (ℝ → ℝ)) : Set Plane :=
  {z | z.1 ∈ I ∧ z.2 ∈ intervalAt a b z.1}

inductive Cylindrical : Set Plane → Prop
  | graph {I} {f : ℝ → ℝ} (hi : openInterval I) (hc : ContinuousOn f I) :
      Cylindrical (graph I f)
  | vertical (p : ℝ) {I} (hi : openInterval I) : Cylindrical ({p} ×ˢ I)
  | band {I a b} (hi : openInterval I)
      (ha : ∀ f, a = some f → ContinuousOn f I) (hb : ∀ f, b = some f → ContinuousOn f I)
      (hne : ∀ x ∈ I, (intervalAt a b x).Nonempty) : Cylindrical (strip I a b)

def Cylinders : Prop :=
  (∀ A, Cylindrical A → Nonempty (Plane ≃ₜ A) ∨ Nonempty (ℝ ≃ₜ A)) ∧
  ∀ (X : Space → Space) (T : Set Plane) (G : Set (Set Plane)), Described T → G.Finite →
    (∀ A ∈ G, Described A ∧ Disjoint T A ∧ Cylindrical A ∧
      unchanging A (fun z => (planeField X z).1) ∧ unchanging A (fun z => (planeField X z).2)) →
    Adapted X T G

/-- The joint real structure and the identifications of the mathematical formulations. -/
def CourseIdentification : Prop :=
  Course ∧ LeafEquivalence ∧ SignedEquivalence ∧ OrientationEquivalence ∧
    CompositionEquivalence ∧ AdaptedEquivalence ∧ Cylinders

end Speissegger.Question
