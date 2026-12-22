module

public import Speissegger.FamilyQuestion

/-! # Any finite number of ordered marks on the same physical return -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.OrderQuestion
open Question FamilyQuestion

set_option autoImplicit false

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def records (V : A × E → E) (W H : Set (A × E)) (M : Set E) (m : ℕ) :
    Set ((A × E × E) × (Fin m → E)) :=
  {w | let (a,x,y) := w.1
    (a,x) ∈ W ∧ (a,y) ∈ W ∧
    ∃ T η, Segment (fun z => V (a,z)) (fibre H a) M η T ∧ η 0 = x ∧ η T = y ∧
      ∃ times : Fin m → ℝ, Monotone times ∧ ∀ i, times i ∈ Icc 0 T ∧ η (times i) = w.2 i}

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

def Returns (L : FirstOrder.Language) [L.Structure ℝ] (D : Set (A × E)) (V : A × E → E)
    (M : Set E) : Prop :=
  ∀ W H, Given L W → Given L H → (∀ w ∈ W, w.2 ∈ M) →
    (∀ a, IsPreconnected (fibre W a)) → (∀ a, Disjoint (fibre H a) (fibre W a)) →
    ∀ m, Names L (records V (W ∩ D) (H ∩ D) M m)

def Families (L : FirstOrder.Language) [L.Structure ℝ] :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A],
    (∀ (V : A × Plane → Plane) D, Given restrictedField (graph D V) → Planar D V →
      Returns L D V univ) ∧
    (∀ (V : A × Space → Space) D, Given restrictedField (graph D V) → Spherical D V →
      Returns L D V sphere)

end Speissegger.OrderQuestion
