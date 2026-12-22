module

public import Speissegger.CycleQuestion

@[expose] public section

/-!
# Parametric scalar transitions and finite compositions

Section coordinates are specified by their graphs on the natural
domain. Relations are allowed too. The transition graph is defined
by actual passage between the indicated points. Composition uses
the same parameters at every step. Defaults can be added to a
single-valued partial graph on the complement of its domain.
-/

noncomputable section
open Set Filter Topology
namespace Speissegger.TransitionQuestion
open Question
open FamilyQuestion (fibre Given Names Segment)

set_option autoImplicit false

variable {A E : Type}

abbrev Scalar (A : Type) := Set (A × ℝ × ℝ)
abbrev Chart (A E : Type) := Set ((A × ℝ) × E)

def scalar (R : Set (A × E × E)) (I O : Chart A E) : Scalar A :=
  {w | let (a,u,v) := w
    ∃ x y, ((a,u),x) ∈ I ∧ (a,x,y) ∈ R ∧ ((a,v),y) ∈ O}

def Single (G : Scalar A) := ∀ a u v w, (a,u,v) ∈ G → (a,u,w) ∈ G → v = w

def composition : List (Scalar A) → Scalar A
  | [] => {w | w.2.1 = w.2.2}
  | G :: Gs => {w | ∃ v, (w.1,w.2.1,v) ∈ G ∧ (w.1,v,w.2.2) ∈ composition Gs}

def completed (G : Scalar A) (c : ℝ) : Scalar A :=
  {w | w ∈ G ∨ ((¬ ∃ v, (w.1,w.2.1,v) ∈ G) ∧ w.2.2 = c)}

def functionGraph (f : A × ℝ → ℝ) : Scalar A := {w | f (w.1,w.2.1) = w.2.2}

variable [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ordinary first-order definability with parameters in any linear
real coordinates. No additional transition symbols are assumed. -/
def InCoordinates (L : FirstOrder.Language) [L.Structure ℝ] (S : Set E) :=
  ∀ n (e : (Fin n → ℝ) →L[ℝ] E), (univ : Set ℝ).Definable L (e ⁻¹' S)

def Result (L : FirstOrder.Language) [L.Structure ℝ] (G : Scalar A) :=
  Given L G ∧ InCoordinates L G ∧
  (Single G → ∀ c : ℝ, ∃ f : A × ℝ → ℝ, functionGraph f = completed G c ∧
    Given L (functionGraph f) ∧ InCoordinates L (functionGraph f))

def ScalarTests (L : FirstOrder.Language) [L.Structure ℝ] (R : Set (A × E × E)) :=
  ∀ I O : Chart A E, Given L I → Given L O → Result L (scalar R I O)

/-- The two ends lie on a single connected gate. Its intersections
with the incoming and outgoing coordinate charts can be disjoint.
Only the open segment has to lie in the allowed interior. -/
def GateTests (L : FirstOrder.Language) [L.Structure ℝ]
    (V : A × E → E) (D : Set (A × E)) (M : Set E) :=
  ∀ W H : Set (A × E), Given L W → Given L H → (∀ w ∈ W, w.2 ∈ M) →
    (∀ a, IsPreconnected (fibre W a)) → (∀ a, Disjoint (fibre H a) (fibre W a)) →
    ScalarTests L (FamilyQuestion.ends V (W ∩ D) (H ∩ D) M)

/-- Add the exact tolerance to the parameters of the transition. -/
def withTolerance (R : Set ((A × Plane × Plane) × ℝ)) :=
  {w : (A × ℝ) × Plane × Plane | ((w.1.1,w.2),w.1.2) ∈ R}

def LocalTests (L : FirstOrder.Language) [L.Structure ℝ]
    (V : A × Plane → Plane) (a : A) (γ : ℝ → Plane) :=
  ∃ B ∈ 𝓝 a, Given L B ∧ ∃ δ > (0:ℝ), ∀ Y : Set (A × Plane), Given L Y →
    let R := FamilyQuestion.transitions V γ B δ Y
    ScalarTests L (withTolerance R) ∧ ScalarTests L (withTolerance {w ∈ R | (w.1.1,w.1.2.2) ∈ Y})

/-- Gate tests apply to all the fields in the family statement.
Each transition can be restricted to any further definable parameter
or coordinate domain before taking a finite composition. -/
def Consequences (L : FirstOrder.Language) [L.Structure ℝ] :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A],
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      (∀ (R : Set (A × E × E)), Given L R → ScalarTests L R) ∧
      (∀ (V : A × E → E) D M, FamilyQuestion.FirstReturns L D V M → GateTests L V D M)) ∧
    (∀ (V : A × Plane → Plane) a γ, FamilyQuestion.LocalTransitions L V a γ → LocalTests L V a γ) ∧
    (∀ G S : Scalar A, Given L G → Given L S → Result L (G ∩ S)) ∧
    ∀ Gs : List (Scalar A), (∀ G ∈ Gs, Given L G) → Result L (composition Gs) ∧
      ((∀ G ∈ Gs, Single G) → Single (composition Gs))

/-- A single o-minimal expansion for all preceding questions and
these scalar transitions in the same language. -/
def Conjecture : Prop :=
  ∃ (d : germs → ℝ) (P : Predicates), (∀ f, 0 < d f) ∧ (∀ k, predicates d k ⊆ P k) ∧
    OMinimal (Question.language (functions d) P) ∧ FamilyQuestion.Families (Question.language (functions d) P) ∧
    CycleQuestion.CoefficientFamilies (Question.language (functions d) P) ∧ Consequences (Question.language (functions d) P)

end Speissegger.TransitionQuestion
