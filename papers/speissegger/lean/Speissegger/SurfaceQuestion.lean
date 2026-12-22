module

public import Speissegger.CycleQuestion

/-!
# Local oriented transitions on the natural domain

Only regularity of the two ends and continuous parameter dependence
there are required. The entire path is allowed to pass through a
continuum of singular points at the reference parameter.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.SurfaceQuestion
open Question FamilyQuestion

set_option autoImplicit false

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def passages (V : A × E → E) (D : Set (A × E)) (M : Set E) (d : E → E → ℝ)
    (γ : ℝ → E) (B : Set A) (δ : ℝ) (Y : Set (A × E)) : Set ((A × E × E) × ℝ) :=
  {w | let (a,x,y) := w.1
    a ∈ B ∧ w.2 ∈ Ioo 0 δ ∧ ∃ T η,
      Segment (fun z => V (a,z)) (fibre Y a)ᶜ (M ∩ fibre D a) η T ∧
      η 0 = x ∧ η T = y ∧ CycleQuestion.follows d γ η T w.2}

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

def endpoint (V : A × E → E) (D : Set (A × E)) (M : Set E) (P : Set A) (w : A × E) :=
  w ∈ D ∧ D ∈ 𝓝[P ×ˢ M] w ∧ ContinuousWithinAt V ((P ×ˢ M) ∩ D) w ∧ V w ≠ 0

def Local (L : FirstOrder.Language) [L.Structure ℝ] (V : A × E → E)
    (D : Set (A × E)) (M : Set E) (d : E → E → ℝ) :=
  ∀ (P : Set A) (a : A) (γ : ℝ → E), Given L P → a ∈ P →
    Given L (graph (Icc 0 1) γ) → ContinuousOn γ (Icc 0 1) → MapsTo γ (Icc 0 1) M →
    endpoint V D M P (a,γ 0) → endpoint V D M P (a,γ 1) →
    ∃ B ∈ 𝓝[P] a, B ⊆ P ∧ Names L B ∧ ∃ δ > (0:ℝ), ∀ Y, Given L Y →
      Names L (passages V D M d γ B δ Y) ∧
      Names L {w ∈ passages V D M d γ B δ Y | (w.1.1,w.1.2.2) ∈ Y}

def Routes (L : FirstOrder.Language) [L.Structure ℝ] :=
  (∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A],
    (∀ (V : A × Plane → Plane) D, Given restrictedField (graph D V) → Planar D V →
      Local L V D univ distance) ∧
    ∀ (V : A × Space → Space) D, Given restrictedField (graph D V) → Spherical D V →
      Local L V D sphere CycleQuestion.chord) ∧
  ∀ k, Local L (CycleQuestion.compactified k) univ sphere CycleQuestion.chord ∧
    FirstReturns L univ (CycleQuestion.compactified k) sphere

end Speissegger.SurfaceQuestion
