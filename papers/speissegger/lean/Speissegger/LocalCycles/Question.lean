module

public import Speissegger.CycleQuestion

@[expose] public section

/-!
# Limit cycles inside definable neighborhoods

The finite selection of sections is independent of the parameters
and of the chosen neighborhood. A return avoids the whole section
until its last point and its closed trace must lie in the chosen set.
The sections themselves need not be contained in that set.
-/

noncomputable section
open Set
namespace Speissegger.LocalCycles
open Question
open FamilyQuestion (Given Names fibre Segment)
open CycleQuestion (Data plane compactified sectionImage Detects IsolatedFixed Orbit LimitCycle)

set_option autoImplicit false

variable {A B E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Relative openness concerns only the part on the surface. -/
def OpenOn (M H : Set E) := ∃ U : Set E, IsOpen U ∧ M ∩ H = M ∩ U

/-- Physical time passage in the chart, avoiding the section in the
open time interval and satisfying the additional test on the closed one. -/
def passage (V : E → E) (M O : Set E) (φ : Plane → E) (S : Set Plane)
    (H : Set E) (x y : Plane) :=
  ∃ T η, Segment V (O \ (φ '' S)) M η T ∧ η 0 = φ x ∧ η T = φ y ∧ MapsTo η (Icc 0 T) H

def graph (V : A × E → E) (M O : Set E) (φ : Plane → E) (W : Set (A × Plane))
    (R : Set ((B × A) × E)) : Set ((B × A) × ℝ × ℝ) :=
  {w | let ((b,a),u,v) := w
    ∃ x y : Plane, (a,x) ∈ W ∧ (a,y) ∈ W ∧ x.1 = u ∧ y.1 = v ∧
      passage (fun z => V (a,z)) M O φ (fibre W a) (fibre R (b,a)) x y}

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Fixed points represent entire orbits contained in the allowed set.
For isolation we require that the particular allowed fibre be open
on the surface. Competing cycles are tested on the whole surface. -/
def Tests (L : FirstOrder.Language) [L.Structure ℝ] (V : A × E → E)
    (M O : Set E) (φ : Plane → E) (W : Set (A × Plane)) :=
  ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (R : Set ((B × A) × E)), Given L R →
    let G := graph V M O φ W R
    Names L G ∧
    (∀ b a u v w, ((b,a),u,v) ∈ G → ((b,a),u,w) ∈ G → v = w) ∧
    (∀ b a u, ((b,a),u,u) ∈ G ↔ ∃ x, (a,x) ∈ W ∧ x.1 = u ∧
      ∃ C, Orbit M (fun z => V (a,z)) C ∧ C ⊆ O ∧ C ⊆ fibre R (b,a) ∧ φ x ∈ C) ∧
    ∀ b a, OpenOn M (fibre R (b,a)) → ∀ u, IsolatedFixed G (b,a) u ↔
      ∃ x, (a,x) ∈ W ∧ x.1 = u ∧
        ∃ C, LimitCycle M (fun z => V (a,z)) C ∧ C ⊆ O ∧ C ⊆ fibre R (b,a) ∧ φ x ∈ C

def Planar (L : FirstOrder.Language) [L.Structure ℝ] (k : ℕ) :=
  ∃ (m : ℕ) (W : Fin m → Set (Data k × Plane)),
    (∀ i, Detects L (plane k) univ univ id (fun a z => plane k (a,z)) (W i) ∧
      Tests L (plane k) univ univ id (W i)) ∧
    ∀ a C, Orbit univ (fun z => plane k (a,z)) C → ∃ i, (C ∩ fibre (W i) a).Nonempty

def Spherical (L : FirstOrder.Language) [L.Structure ℝ] (k : ℕ) :=
  ∃ (F : Finset Space) (m : ℕ) (W : Space → Fin m → Set (Data k × Plane)),
    (↑F : Set Space) ⊆ sphere ∧
    (∀ n ∈ F, ∀ i, Detects L (compactified k) sphere (sphere \ {pole n}) (fromChart n)
      (fun a => chartVelocity n (fun z => compactified k (a,z))) (W n i) ∧
      Tests L (compactified k) sphere (sphere \ {pole n}) (fromChart n) (W n i)) ∧
    ∀ a C, Orbit sphere (fun z => compactified k (a,z)) C →
      ∃ n ∈ F, pole n ∉ C ∧ ∃ i, (C ∩ sectionImage (fromChart n) (W n i) a).Nonempty

def Families (L : FirstOrder.Language) [L.Structure ℝ] := ∀ k, Planar L k ∧ Spherical L k

def Conjecture : Prop :=
  ∃ (d : germs → ℝ) (P : Predicates), (∀ f, 0 < d f) ∧ (∀ k, predicates d k ⊆ P k) ∧
    OMinimal (Question.language (functions d) P) ∧
    FamilyQuestion.Families (Question.language (functions d) P) ∧
    CycleQuestion.CoefficientFamilies (Question.language (functions d) P) ∧
    Families (Question.language (functions d) P)

end Speissegger.LocalCycles
