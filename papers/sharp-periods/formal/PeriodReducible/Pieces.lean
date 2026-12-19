module

public import PeriodReducible.Separate
public import PeriodReducible.ClosedSupports

@[expose] public section

/-!
# Degree dependent smooth presentations of closed sets
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Reducible

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry

open scoped Classical

variable {X : Scheme.{0}} {K : Type} [Field K] (f : X ⟶ Spec (.of K)) (U : Set X) (d : ℕ)

/-- Smoothness is asked on representatives of the underlying closed
sets. It is never required of the original scheme structure. -/
structure Pieces where
  Label : Type
  finite : Fintype Label
  someLabel : Nonempty Label
  piece : Label → Set X
  covers : Finset.univ.sup piece = U
  faces : ∀ s : Finset Label, s.Nonempty → s.card ≤ d+1 →
    ∃ (Y : Scheme) (j : Y ⟶ X), IsClosedImmersion j ∧ AlgebraicGeometry.Smooth (j ≫ f) ∧
      Set.range j = s.inf piece

attribute [instance] Pieces.finite Pieces.someLabel

variable {f U d} (C : Pieces f U d)

namespace Pieces

abbrev Face := {s : Finset C.Label // s.Nonempty ∧ s.card ≤ d+1}

def side (b : Bool) (i : C.Label) := layers b (C.piece i)

theorem union (b : Bool) : Finset.univ.sup (C.side b) = layers b U := by
  change Finset.univ.sup (fun i => {z : Fin 2 × X | z.1 = 0 ∨ b = true} ∩ Prod.snd ⁻¹' C.piece i) = _
  rw [union_inter,union_inverse,C.covers]
  rfl

theorem intersection (b : Bool) (s : C.Face) :
    s.val.inf (C.side b) = layers b (s.val.inf C.piece) := by
  change s.val.inf (fun i => {z : Fin 2 × X | z.1 = 0 ∨ b = true} ∩ Prod.snd ⁻¹' C.piece i) = _
  rw [intersection_inter _ _ _ s.prop.1,intersection_inverse]
  rfl

theorem present (b : Bool) (s : C.Face) :
    ∃ W : Member X, W.set = s.val.inf (C.side b) ∧ ∀ i, AlgebraicGeometry.Smooth (W.f i ≫ f) := by
  obtain ⟨Y,j,hj,hf,he⟩ := C.faces s.val s.prop.1 s.prop.2
  rw [C.intersection,← he]
  exact represent f j b

def member (b : Bool) (s : C.Face) := (C.present b s).choose

theorem member_eq (b : Bool) (s : C.Face) : (C.member b s).set = s.val.inf (C.side b) :=
  (C.present b s).choose_spec.1

end Pieces

variable (f d) (V : Member X)

/-- Independent decompositions on the two underlying supports. -/
structure Independent where
  part (i : Fin 2) : Pieces f (Set.range (V.f i)) d

namespace Independent

variable {f V d} (E : Independent f d V)

abbrev Face := Σ i, Bool × (E.part i).Face
abbrev Family := E.Face × Fin 2

def member (w : E.Face) := (E.part w.1).member w.2.1 w.2.2

def source (t : E.Family) := (E.member t.1).Y t.2

def arrow (t : E.Family) : E.source t ⟶ X := (E.member t.1).f t.2

instance (t : E.Family) : IsClosedImmersion (E.arrow t) := (E.member t.1).closed t.2
instance (t : E.Family) : AlgebraicGeometry.Smooth (E.arrow t ≫ f) :=
  ((E.part t.1.1).present t.1.2.1 t.1.2.2).choose_spec.2 t.2

end Independent

end SharpPeriods.Reducible
