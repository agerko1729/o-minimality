module

public import PeriodRelativeBettiZero.Mapping
public import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

@[expose] public section

/-!
# Relative component indices are the ordinary path components disjoint from the marking
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Zero

open scoped BigOperators

open CategoryTheory Opposite Set Cycles.Transport
open scoped Simplicial

variable (P : SSetPair.{0})

def simplicial : Component P ≃ P.right.π₀ where
  toFun := Quot.lift SSet.π₀.mk (by
    rintro _ _ ⟨a,rfl,rfl⟩
    exact (SSet.π₀.sound (SSet.Edge.mk' a)).symm)
  invFun := SSet.π₀.lift (component P) (fun x y e =>
    (Quot.sound (show link P y x from ⟨e.edge,e.tgt_eq,e.src_eq⟩)).symm)
  left_inv x := Quot.inductionOn x fun _ => rfl
  right_inv x := by
    obtain ⟨a,rfl⟩ := SSet.π₀.mk_surjective x
    rfl

variable (T : TopPair.{0})

def pathComponents : Component (singularPair T) ≃ ZerothHomotopy T.right :=
  (simplicial (singularPair T)).trans TopCat.zerothHomotopyEquiv.symm

theorem path_value (a : vertex (singularPair T)) :
    pathComponents T (component (singularPair T) a) = ZerothHomotopy.mk (TopCat.toSSetObj₀Equiv a) :=
  TopCat.zerothHomotopyEquiv_symm_mk _

def hits := range (fun a : T.left => ZerothHomotopy.mk (T.hom a))

theorem path_marked (x : Component (singularPair T)) :
    x ∈ boundary (singularPair T) ↔ pathComponents T x ∈ hits T := by
  let f := (singularPair T).hom.app (op ⦋0⦌)
  have eq (a : (singularPair T).left.obj (op ⦋0⦌)) :
      pathComponents T (component (singularPair T) (f a)) =
        ZerothHomotopy.mk (T.hom (TopCat.toSSetObj₀Equiv a)) := path_value T (f a)
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨_,(eq a).symm⟩
  rintro ⟨v,hv⟩
  obtain ⟨a,rfl⟩ := TopCat.toSSetObj₀Equiv.surjective v
  exact ⟨f a,⟨a,rfl⟩,(pathComponents T).injective ((eq a).trans hv)⟩

abbrev Unmarked := {x : ZerothHomotopy T.right // x ∉ hits T}

def unmarked : indices T ≃ Unmarked T :=
  (pathComponents T).subtypeEquiv (fun x => not_congr (path_marked T x))

end SharpPeriods.RelativeBetti.Zero
