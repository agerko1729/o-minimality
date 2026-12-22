module

public import Speissegger.Question
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Simultaneous definability for families of fields

The only dependencies of this statement are Mathlib and the preceding
question. Domains can be unbounded. The graph of a family of velocities
is given by an arbitrary formula with parameters in the ordered real
field with restricted analytic functions. No continuity is required in
the field parameters for the first-return assertions.

For the local analytic assertion the tolerance is a variable. A segment
must follow the indicated path in order, after an arbitrary continuous
strictly increasing change of time. One can require avoidance of a
specified set throughout the open time interval.
-/

@[expose] public section
noncomputable section
open Set Filter Topology FirstOrder.Language.Structure
namespace Speissegger.FamilyQuestion
open Question

set_option autoImplicit false

/-! ## The input and output languages -/

inductive Operation : ℕ → Type
  | constant (a : ℝ) : Operation 0
  | add : Operation 2
  | multiply : Operation 2
  | negate : Operation 1
  | restricted {n : ℕ} (a b : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
      (h : AnalyticOnNhd ℝ f (Icc a b)) : Operation n

inductive Relation : ℕ → Type
  | less : Relation 2

def restrictedField : FirstOrder.Language where
  Functions := Operation
  Relations := Relation

def value : {k : ℕ} → Operation k → (Fin k → ℝ) → ℝ
  | _, .constant a, _ => a
  | _, .add, x => x 0 + x 1
  | _, .multiply, x => x 0 * x 1
  | _, .negate, x => -x 0
  | _, .restricted a b f _, x => (Icc a b).indicator f x

def holds : {k : ℕ} → Relation k → (Fin k → ℝ) → Prop
  | _, .less, x => x 0 < x 1

instance : restrictedField.Structure ℝ where
  funMap := value
  RelMap := holds

variable {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A first-order formula with parameters evaluated in linear coordinates. -/
def Given (L : FirstOrder.Language) [L.Structure ℝ] (S : Set E) : Prop :=
  ∃ (n : ℕ) (T : Set (Fin n → ℝ)) (e : E →L[ℝ] (Fin n → ℝ)),
    (univ : Set ℝ).Definable L T ∧ S = e ⁻¹' T

/-- One relation symbol for all values of the displayed coordinates. -/
def Names (L : FirstOrder.Language) [L.Structure ℝ] (S : Set E) : Prop :=
  ∀ (n : ℕ) (e : (Fin n → ℝ) →L[ℝ] E), ∃ R : L.Relations n,
    ∀ x : Fin n → ℝ, RelMap R x ↔ e x ∈ S

/-! ## Regular segments and first returns -/

def fibre {Y : Type} (D : Set (A × Y)) (a : A) := {y | (a,y) ∈ D}

def Segment (V : E → E) (H C : Set E) (η : ℝ → E) (T : ℝ) : Prop :=
  0 < T ∧ (∀ t ∈ Icc 0 T, HasDerivAt η (V (η t)) t) ∧
    (∀ t ∈ Icc 0 T, V (η t) ≠ 0) ∧ (∀ t ∈ Ioo 0 T, η t ∈ H) ∧
    ∀ t ∈ Icc 0 T, η t ∈ C

def marked (V : A × E → E) (W H : Set (A × E)) (C : Set E) : Set ((A × E × E) × E) :=
  {w | let (a,x,y) := w.1
    (a,x) ∈ W ∧ (a,y) ∈ W ∧
    ∃ T η, Segment (fun z => V (a,z)) (fibre H a) C η T ∧
      η 0 = x ∧ η T = y ∧ w.2 ∈ η '' Icc 0 T}

def ends (V : A × E → E) (W H : Set (A × E)) (C : Set E) : Set (A × E × E) :=
  {w | ∃ z, (w,z) ∈ marked V W H C}

def Planar (D : Set (A × Plane)) (V : A × Plane → Plane) : Prop :=
  ∀ a, IsOpen (fibre D a) ∧ ContDiffOn ℝ 1 (fun z => V (a,z)) (fibre D a)

def Spherical (D : Set (A × Space)) (V : A × Space → Space) : Prop :=
  (∀ a n, n ∈ sphere → IsOpen (fromChart n ⁻¹' fibre D a)) ∧
  (∀ a n, n ∈ sphere →
    ContDiffOn ℝ 1 (fun z => V (a,fromChart n z)) (fromChart n ⁻¹' fibre D a)) ∧
  ∀ a z, z ∈ sphere → (a,z) ∈ D → dot z (V (a,z)) = 0

abbrev Coeff (k : ℕ) := Fin (k+1) × Fin (k+1) → ℝ

def evaluate {k : ℕ} (a : Coeff k) (z : Plane) :=
  ∑ i, a i * z.1^i.1.val * z.2^i.2.val

def polynomial (k : ℕ) (p : (Coeff k × Coeff k) × Plane) : Plane :=
  (evaluate p.1.1 p.2,evaluate p.1.2 p.2)

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

def FirstReturns (L : FirstOrder.Language) [L.Structure ℝ]
    (D : Set (A × E)) (V : A × E → E) (C : Set E) : Prop :=
  ∀ W H : Set (A × E), Given L W → Given L H → (∀ w ∈ W, w.2 ∈ C) →
    (∀ a, IsPreconnected (fibre W a)) → (∀ a, Disjoint (fibre H a) (fibre W a)) →
    Names L (ends V (W ∩ D) (H ∩ D) C) ∧ Names L (marked V (W ∩ D) (H ∩ D) C)

/-! ## Exact oriented local transitions -/

def distance (p q : Plane) := Real.sqrt ((p.1-q.1)^2 + (p.2-q.2)^2)

def follows (γ η : ℝ → Plane) (T ε : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ StrictMonoOn f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = T ∧
    ∀ s ∈ Icc 0 1, distance (η (f s)) (γ s) < ε

def transitions (V : A × Plane → Plane) (γ : ℝ → Plane) (B : Set A) (δ : ℝ)
    (Y : Set (A × Plane)) : Set ((A × Plane × Plane) × ℝ) :=
  {w | let (a,x,y) := w.1
    a ∈ B ∧ 0 < w.2 ∧ w.2 < δ ∧
    ∃ T η, Segment (fun z => V (a,z)) (fibre Y a)ᶜ univ η T ∧
      η 0 = x ∧ η T = y ∧ follows γ η T w.2}

def LocalTransitions (L : FirstOrder.Language) [L.Structure ℝ] (V : A × Plane → Plane)
    (a : A) (γ : ℝ → Plane) : Prop :=
  ∃ B ∈ 𝓝 a, Names L B ∧ ∃ δ > (0:ℝ), ∀ Y : Set (A × Plane), Given L Y →
    Names L (transitions V γ B δ Y) ∧
    Names L {w ∈ transitions V γ B δ Y | (w.1.1,w.1.2.2) ∈ Y}

def Families (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  (∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A],
    (∀ (V : A × Plane → Plane) D, Given restrictedField (graph D V) → Planar D V →
      FirstReturns L D V univ) ∧
    (∀ (V : A × Space → Space) D, Given restrictedField (graph D V) → Spherical D V →
      FirstReturns L D V sphere) ∧
    ∀ (V : A × Plane → Plane) a γ, Given L (graph (Icc 0 1) γ) → ContinuousOn γ (Icc 0 1) →
      (∀ s ∈ Icc 0 1, AnalyticAt ℝ V (a,γ s)) → V (a,γ 0) ≠ 0 → V (a,γ 1) ≠ 0 →
      LocalTransitions L V a γ) ∧
  ∀ k, FirstReturns L univ (polynomial k) univ ∧
    ∀ a γ, Given L (graph (Icc 0 1) γ) → ContinuousOn γ (Icc 0 1) →
      polynomial k (a,γ 0) ≠ 0 → polynomial k (a,γ 1) ≠ 0 → LocalTransitions L (polynomial k) a γ

/-- The same expansion also contains every operation and predicate
required in the spherical and almost regular conjectures. -/
def Conjecture : Prop :=
  ∃ (d : germs → ℝ) (P : Predicates), (∀ f, 0 < d f) ∧ (∀ k, predicates d k ⊆ P k) ∧
    OMinimal (language (functions d) P) ∧ Families (language (functions d) P)

end Speissegger.FamilyQuestion
