module

public import PeriodCech.Contract
public import PeriodCycles.Small

@[expose] public section

/-!
# The Čech diagram of a finite open cover of a topological pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

variable {X : Type} [TopologicalSpace X] {m : ℕ}

structure Cover (X : Type) [TopologicalSpace X] (m : ℕ) where
  opens : Fin m → Set X
  isOpen : ∀ i, IsOpen (opens i)
  covers : ∀ x, ∃ i, x ∈ opens i

namespace Cover

variable (U : Cover X m) (A : Set X)

def part : Vertex m → Set X := Fin.cons A U.opens
def intersection (i : Index m) := {x | ∀ a ∈ setAt i, x ∈ U.part A a}

theorem intersection_mono {i j : Index m} (h : setAt i ⊆ setAt j) :
    U.intersection A j ⊆ U.intersection A i :=
  fun _ hx _ ha => hx _ (h ha)

@[simp] theorem intersection_single (a : Fin m) : U.intersection A (single a) = U.opens a := by
  ext x
  simp [intersection,part]

def small (n : ℕ) := {σ : Simp X n | ∃ a, σ ∈ within (U.opens a) n}

def system : Diagram.System (shape m) where
  X i := TopCat.of (U.intersection A i)
  map _ _ e := ⟨fun x => ⟨x.val,U.intersection_mono A (adj e).subset x.2⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- Coordinates for the individual intersections may be chosen
independently. Only their maps to the underlying pair must agree. -/
structure Atlas (D : Diagram.System (shape m)) where
  map : ∀ i : Index m, C(D.X i,X)
  embedding : ∀ i, Topology.IsEmbedding (map i)
  image : ∀ i, range (map i) = U.intersection A i
  comm : ∀ i j (e : (shape m).Edge i j), (map i).comp (D.map i j e) = map j

def atlas : U.Atlas A (U.system A) where
  map i := incl (U.intersection A i)
  embedding _ := Topology.IsEmbedding.subtypeVal
  image _ := Subtype.range_val
  comm _ _ _ := rfl

end Cover
end SharpPeriods.Cech
