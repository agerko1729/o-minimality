module

public import Speissegger.QuestionAdapted

/-!
# One real structure for the two 2022 conjectures

The adapted cells and chart velocity are given in ordinary planar
coordinates. Geometric maps are named on their entire domains.
Scalar inverse-coordinate compositions and almost regular functions
are named on all sufficiently short intervals.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


def represented (d : germs → ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ ε > 0, ∀ a > 0, (a < ε ∨ AnalyticOnNhd ℝ f (Ioc 0 a)) →
    (Ioo 0 a).indicator f ∈ functions d ∧
    ∀ k (e : (Fin k → ℝ) →L[ℝ] ℝ × ℝ), e ⁻¹' graph (Ioo 0 a) f ∈ predicates d k

def CourseAt (d : germs → ℝ) : Prop :=
  (∀ f, 0 < d f) ∧ OMinimal (expansion d) ∧
    (∀ f, AlmostRegular f → represented d f) ∧
    ∀ X, AnalyticField X →
      (∀ k (e : (Fin k → ℝ) →L[ℝ] Plane × Plane), e ⁻¹' graph univ (planeField X) ∈ fields k) ∧
      ∀ T G, Adapted X T G → ∀ w,
        let W := gates T w
        let C := interiors G
        ∃ F B : Space → Space, graph univ F = orientedGraph X W C ∧
          graph univ B = backwardGraph X W C ∧
          (∀ k (e : (Fin k → ℝ) →L[ℝ] Space × Space),
            e ⁻¹' graph univ F ∈ predicates d k ∧ e ⁻¹' graph univ B ∈ predicates d k) ∧
          ∀ ξ η b f, (coordinates F ξ η b f ∨ coordinates B ξ η b f) → represented d f

def Course : Prop := ∃ d, CourseAt d

end Speissegger.Question
