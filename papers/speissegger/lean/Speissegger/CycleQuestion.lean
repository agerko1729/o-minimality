module

public import Speissegger.FamilyQuestion
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Scalar transition maps detecting limit cycles in polynomial families

The statement uses only Mathlib and the preceding two questions.
The degree bound is on total degree. The same coefficients give the
planar field and its tangent homogeneous lift to the unit sphere.

Every section is an open analytic transverse curve or empty. The
coordinate of a point on it is its abscissa in the indicated chart.
A return has positive physical time and no intermediate visit to
the section. It is defined only for points that actually return.
For the sphere finitely many fixed charts suffice. A return in a
chart avoids its pole. Isolation is relative to the whole sphere.
-/

noncomputable section
open Set Filter Topology
namespace Speissegger.CycleQuestion
open Question
open FamilyQuestion (Coeff Names Given fibre Segment)

set_option autoImplicit false

/-! ## Polynomial fields of total degree at most k -/

abbrev Data (k : ℕ) := Coeff k × Coeff k
def terms (k : ℕ) := Finset.univ.filter (fun i : Fin (k+1) × Fin (k+1) => i.1.val+i.2.val ≤ k)

def homogeneous {k : ℕ} (c : Coeff k) (x : Space) :=
  ∑ i ∈ terms k, c i * x.1.1^i.1.val * x.1.2^i.2.val * x.2^(k-(i.1.val+i.2.val))

def lift {k : ℕ} (a : Data k) (x : Space) : Space := ((homogeneous a.1 x,homogeneous a.2 x),0)

def plane (k : ℕ) (w : Data k × Plane) := (lift w.1 (w.2,1)).1

def compactified (k : ℕ) (w : Data k × Space) := lift w.1 w.2 - dot w.2 (lift w.1 w.2) • w.2

/-! ## Periodic orbits and their isolation in the phase space -/

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Periodic (X : E → E) (C : Set E) : Prop :=
  ∃ η : ℝ → E, (∀ t, HasDerivAt η (X (η t)) t) ∧
    (∃ T > (0:ℝ), ∀ t, η (t+T) = η t) ∧ (∃ s t, η s ≠ η t) ∧ range η = C

def Orbit (M : Set E) (X : E → E) (C : Set E) := Periodic X C ∧ C ⊆ M

def LimitCycle (M : Set E) (X : E → E) (C : Set E) :=
  Orbit M X C ∧ ∃ U : Set E, IsOpen U ∧ C ⊆ U ∧
    ∀ D, Orbit M X D → D ⊆ U → D = C

def pairs (M : Set E) (V : A × E → E) :=
  {w : A × E × E | ∃ C, Orbit M (fun z => V (w.1,z)) C ∧ w.2.1 ∈ C ∧ w.2.2 ∈ C}

def cycles (M : Set E) (V : A × E → E) :=
  {w : A × E × E | ∃ C, LimitCycle M (fun z => V (w.1,z)) C ∧ w.2.1 ∈ C ∧ w.2.2 ∈ C}

/-! ## Physical first-return graphs in one real coordinate -/

def Transverse (X : Plane → Plane) (S : Set Plane) :=
  ∃ (I : Set ℝ) (σ : ℝ → Plane), IsOpen I ∧ I.OrdConnected ∧ AnalyticOnNhd ℝ σ I ∧
    StrictMonoOn (fun t => (σ t).1) I ∧ S = σ '' I ∧
    ∀ t ∈ I, 0 < (deriv σ t).1 ∧
      (X (σ t)).1 * (deriv σ t).2 - (X (σ t)).2 * (deriv σ t).1 ≠ 0

def sectionImage (φ : Plane → E) (W : Set (A × Plane)) (a : A) := φ '' fibre W a

def transition (V : A × E → E) (M O : Set E) (φ : Plane → E) (W : Set (A × Plane)) :
    Set (A × ℝ × ℝ) :=
  {w | let (a,u,v) := w
    ∃ x y : Plane, (a,x) ∈ W ∧ (a,y) ∈ W ∧ x.1 = u ∧ y.1 = v ∧
      ∃ T η, Segment (fun z => V (a,z)) (O \ sectionImage φ W a) M η T ∧ η 0 = φ x ∧ η T = φ y}

def IsolatedFixed (G : Set (A × ℝ × ℝ)) (a : A) (u : ℝ) :=
  (a,u,u) ∈ G ∧ ∀ᶠ v in 𝓝 u, (a,v,v) ∈ G → v = u

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The graph is named jointly in all coefficients and both real
coordinates. Fixed points, including their isolation, have the
given interpretation as whole periodic orbits in the chart. -/
def Detects (L : FirstOrder.Language) [L.Structure ℝ] (V : A × E → E) (M O : Set E)
    (φ : Plane → E) (X : A → Plane → Plane) (W : Set (A × Plane)) :=
  let G := transition V M O φ W
  Names L W ∧ Names L G ∧ (∀ a, Transverse (X a) (fibre W a)) ∧
  (∀ a u v w, (a,u,v) ∈ G → (a,u,w) ∈ G → v = w) ∧
  (∀ a C, Orbit M (fun z => V (a,z)) C → C ⊆ O → (C ∩ sectionImage φ W a).Subsingleton) ∧
  (∀ a u, (a,u,u) ∈ G ↔ ∃ x, (a,x) ∈ W ∧ x.1 = u ∧
    ∃ C, Orbit M (fun z => V (a,z)) C ∧ C ⊆ O ∧ φ x ∈ C) ∧
  ∀ a u, IsolatedFixed G a u ↔ ∃ x, (a,x) ∈ W ∧ x.1 = u ∧
    ∃ C, LimitCycle M (fun z => V (a,z)) C ∧ C ⊆ O ∧ φ x ∈ C

def Planar (L : FirstOrder.Language) [L.Structure ℝ] (k : ℕ) :=
  ∃ (m : ℕ) (W : Fin m → Set (Data k × Plane)),
    (∀ i, Detects L (plane k) univ univ id (fun a z => plane k (a,z)) (W i)) ∧
    ∀ a C, Orbit univ (fun z => plane k (a,z)) C → ∃ i, (C ∩ fibre (W i) a).Nonempty

def Spherical (L : FirstOrder.Language) [L.Structure ℝ] (k : ℕ) :=
  ∃ (F : Finset Space) (m : ℕ) (W : Space → Fin m → Set (Data k × Plane)),
    (↑F : Set Space) ⊆ sphere ∧
    (∀ n ∈ F, ∀ i, Detects L (compactified k) sphere (sphere \ {pole n}) (fromChart n)
      (fun a => chartVelocity n (fun z => compactified k (a,z))) (W n i)) ∧
    ∀ a C, Orbit sphere (fun z => compactified k (a,z)) C →
      ∃ n ∈ F, pole n ∉ C ∧ ∃ i, (C ∩ sectionImage (fromChart n) (W n i) a).Nonempty

/-! ## Testing an oriented periodic arc against a moving reference -/

def chord (x y : Space) :=
  Real.sqrt ((x.1.1-y.1.1)^2 + (x.1.2-y.1.2)^2 + (x.2-y.2)^2)

def follows (d : E → E → ℝ) (γ η : ℝ → E) (T e : ℝ) :=
  ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ StrictMonoOn f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = T ∧
    ∀ t ∈ Icc 0 1, d (η (f t)) (γ t) < e

/-- Positive initial arc of one full circuit. Setting the final mark
equal to the initial point tests the full circuit. -/
def arcs (V : A × E → E) (M : Set E) (d : E → E → ℝ) (g : A → ℝ → E) (S : Set (A × E)) :=
  {w : (A × E × E) × ℝ | let (a,x,z) := w.1
    ∃ T η, Segment (fun p => V (a,p)) ({x}ᶜ \ fibre S a) M η T ∧
      η 0 = x ∧ η T = x ∧ ∃ q ∈ Ioc 0 T, η q = z ∧ follows d (g a) η q w.2}

def Common (L : FirstOrder.Language) [L.Structure ℝ] (V : A × E → E) (M : Set E) (d : E → E → ℝ) :=
  Names L (pairs M V) ∧ Names L (cycles M V) ∧
  (∃ N : ℕ, ∀ a, {C | LimitCycle M (fun z => V (a,z)) C}.encard ≤ N) ∧
  ∀ (g : A → ℝ → E) (S : Set (A × E)), Given L (graph (univ ×ˢ Icc 0 1) (fun w => g w.1 w.2)) →
    (∀ a, ContinuousOn (g a) (Icc 0 1)) → (∀ a, MapsTo (g a) (Icc 0 1) M) → Given L S →
    Names L (arcs V M d g S)

def CoefficientFamilies (L : FirstOrder.Language) [L.Structure ℝ] :=
  ∀ k : ℕ, Planar L k ∧ Spherical L k ∧ Common L (plane k) univ FamilyQuestion.distance ∧
    Common L (compactified k) sphere chord

/-- One expansion for all the coefficient families, scalar maps
and predicates of the preceding questions. -/
def Conjecture : Prop :=
  ∃ (d : germs → ℝ) (P : Predicates), (∀ f, 0 < d f) ∧ (∀ k, predicates d k ⊆ P k) ∧
    OMinimal (Question.language (functions d) P) ∧ FamilyQuestion.Families (Question.language (functions d) P) ∧
    CoefficientFamilies (Question.language (functions d) P)

end Speissegger.CycleQuestion
