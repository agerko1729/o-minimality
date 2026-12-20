module

public import PeriodHypercover.Shell

@[expose] public section

/-!
# Finite-type matching schemes
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace

namespace Truncated

variable {N k : ℕ} {D : Truncated N} {hk : k ≤ N} {n : ℕ}


/-- Impose all compatibility equations on the product of the face objects. -/
def Bounded.shell (h : D.Bounded) (hk : k ≤ N) (n : ℕ) : D.Shell hk n := by
  let X := fun s : Slot k n => h.space (s.bound.trans hk)
  let Y := fun r : Relation k n => X r.child
  let B := Box.make X
  let E := Box.make Y
  let p : ∀ s : Slot k n, B.base.obj ⟶ D.X s.1.val := B.get
  let q : ∀ r : Relation k n, E.base.obj ⟶ D.X r.2.1.val := E.get
  let t := fun r : Relation k n => D.map (r.2.bound.trans hk) (r.1.bound.trans hk) r.2.2
  let f := E.lift (fun r => p r.child)
  let g := E.lift (fun r => p r.1 ≫ t r)
  have ef (r) : f ≫ q r = p r.child := E.read _ _
  have eg (r) : g ≫ q r = p r.1 ≫ t r := E.read _ _
  let F := Equation.make f g
  let G : D.Boundary hk n F.base.obj := {
    get := fun hj u => F.inc ≫ p (slot hj u)
    agree := by
      intro i j hi hj u v
      let r : Relation k n := ⟨slot hj v,slot hi u⟩
      have e := congrArg (· ≫ q r) F.agree
      rw [Category.assoc,Category.assoc,ef,eg,← Category.assoc] at e
      exact e }
  let l {A} (x : D.Boundary hk n A) := B.lift fun s => x.get s.bound s.2
  have el {A} (x : D.Boundary hk n A) (s) : l x ≫ p s = x.get s.bound s.2 := B.read _ _
  have w {A} (x : D.Boundary hk n A) : l x ≫ f = l x ≫ g := by
    apply E.ext'
    intro r
    change (l x ≫ f) ≫ q r = (l x ≫ g) ≫ q r
    rw [Category.assoc,Category.assoc,ef,eg,← Category.assoc,el x r.1]
    exact (el x r.child).trans (x.agree r.2.bound r.1.bound r.2.2 r.1.2)
  refine ⟨F.base,G,fun x => F.lift (l x) (w x),?_,?_,?_⟩
  · intro A x j hj u
    change _ ≫ (F.inc ≫ p (slot hj u)) = _
    rw [← Category.assoc,F.read,el]
    rfl
  · intro A a b e
    refine F.ext' _ _ (B.ext' _ _ fun s => ?_)
    change (a ≫ F.inc) ≫ p s = (b ≫ F.inc) ≫ p s
    rw [Category.assoc,Category.assoc]
    exact e s.bound s.2
  · intro W _ z e
    refine F.cont _ (B.cont _ fun s => ?_)
    change Continuous (along (p s) ∘ along F.inc ∘ z)
    rw [← comp_assoc,← along_comp]
    exact e s.bound s.2

end Truncated

end SharpPeriods.Hypercover
