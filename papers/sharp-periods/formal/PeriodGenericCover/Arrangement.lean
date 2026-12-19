module

public import PeriodReducible.Independent

@[expose] public section

/-!
# Closed arrangements whose intersections may themselves be reducible
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Reducible

open scoped Classical

variable {X : Scheme.{0}} {K : Type} [Field K] (f : X ⟶ Spec (.of K))

/-- The collection of generators can be infinite. Each union is finite. -/
inductive Built (P : Set X → Prop) : Set X → Prop
  | one {S} (h : P S) : Built P S
  | union {S T} (h : Built P S) (g : Built P T) : Built P (S ∪ T)

/-- Generators are smooth closed supports. Their pairwise intersections
are finite unions of generators. The empty scheme may be a generator. -/
structure Arrangement where
  good : Set X → Prop
  member : ∀ S, good S → ∃ (Y : Scheme) (j : Y ⟶ X),
    IsClosedImmersion j ∧ AlgebraicGeometry.Smooth (j ≫ f) ∧ Set.range j = S
  inter : ∀ S T, good S → good T → Built good (S ∩ T)

variable {f} (F : Arrangement f) {S T : Set X}

theorem Arrangement.intersection (h : Built F.good S) (g : Built F.good T) :
    Built F.good (S ∩ T) := by
  induction h with
  | one a =>
    induction g with
    | one b => exact F.inter _ _ a b
    | union _ _ ih ij => rw [Set.inter_union_distrib_left];exact .union ih ij
  | union _ _ ih ij => rw [Set.union_inter_distrib_right];exact .union ih ij

theorem layers_union (b : Bool) : layers b (S ∪ T) = layers b S ∪ layers b T := by
  ext x
  exact and_or_left

theorem layers_inter (b : Bool) : layers b (S ∩ T) = layers b S ∩ layers b T := by
  ext x
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

/-- Degree induction allows a singular intersection without a
dimension argument or a bound on the size of its decomposition. -/
theorem Arrangement.induce (G : Set X → ℕ → Prop)
    (hg : ∀ S k, F.good S → G S k) (hz : ∀ S T, G S 0 → G T 0 → G (S ∪ T) 0)
    (hb : Binary G) (k : ℕ) (h : Built F.good S) : G S k := by
  induction k generalizing S with
  | zero =>
    induction h with
    | one a => exact hg _ 0 a
    | union _ _ ih ij => exact hz _ _ ih ij
  | succ k ih =>
    induction h with
    | one a => exact hg _ _ a
    | union a b hi hj => exact hb _ _ _ hi hj (ih (F.intersection a b))

variable (V : Member X) (d : ℕ) (hv : ∀ i, AlgebraicGeometry.Smooth (V.f i ≫ f))

/-- A single smooth embedded pair can always use the
degree-bounded criterion. -/
def single : Independent f d V where
  part i := {
    Label := Unit
    finite := inferInstance
    someLabel := inferInstance
    piece := fun _ => Set.range (V.f i)
    covers := Finset.sup_const Finset.univ_nonempty _
    faces := fun _ h _ => ⟨V.Y i,V.f i,inferInstance,hv i,(Finset.inf_const h _).symm⟩ }

end SharpPeriods.GenericCover
