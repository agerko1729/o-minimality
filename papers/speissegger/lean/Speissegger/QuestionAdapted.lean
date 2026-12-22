module

public import Speissegger.QuestionComposition

/-!
# The progression for cells in ordinary plane coordinates

Use the unreflected chart whose omitted point is the north pole.
The union of transverse cells is lifted to the sphere. The pole may
be added as another gate, separately from the default symbol.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


def omitted : Space := ((0,0),1)
def position (p : Space) : Plane := (p.1.1 / (1-p.2),p.1.2 / (1-p.2))
def liftPoint (z : Plane) : Space :=
  let s := 1 + z.1*z.1 + z.2*z.2
  ((2*z.1/s,2*z.2/s),1-2/s)

def planeField (X : Space → Space) (z : Plane) : Plane :=
  fderiv ℝ position (liftPoint z) (X (liftPoint z))

def gates (T : Set Plane) (w : Bool) : Set Space :=
  if w then insert omitted (liftPoint '' T) else liftPoint '' T

def interiors (G : Set (Set Plane)) : Set (Set Space) := (fun A => liftPoint '' A) '' G

def unchanging (A : Set Plane) (f : Plane → ℝ) : Prop :=
  (∀ z ∈ A, 0 ≤ f z) ∨ (∀ z ∈ A, f z ≤ 0)

def Adapted (X : Space → Space) (T : Set Plane) (G : Set (Set Plane)) : Prop :=
  Described T ∧ G.Finite ∧
  ∀ A ∈ G, Described A ∧ Disjoint T A ∧ (Nonempty (Plane ≃ₜ A) ∨ Nonempty (ℝ ≃ₜ A)) ∧
    unchanging A (fun z => (planeField X z).1) ∧ unchanging A (fun z => (planeField X z).2)

def AdaptedEquivalence : Prop :=
  ∀ X, AnalyticField X →
    (∀ k (e : (Fin k → ℝ) →L[ℝ] Plane × Plane), e ⁻¹' graph univ (planeField X) ∈ fields k) ∧
    ∀ T G, Adapted X T G → ∀ w,
      let W := gates T w
      let C := interiors G
      Sections W C ∧ (∀ H ∈ C, signCell X H) ∧
      orientedGraph X W C = forwardGraph X W C ∧
      ∀ d k (e : (Fin k → ℝ) →L[ℝ] Space × Space),
        e ⁻¹' orientedGraph X W C ∈ predicates d k ∧ e ⁻¹' backwardGraph X W C ∈ predicates d k

end Speissegger.Question
