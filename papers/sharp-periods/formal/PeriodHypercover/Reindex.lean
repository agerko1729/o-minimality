module

public import PeriodHypercover.Products

@[expose] public section

/-!
# Reindexing finite products of schemes
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace


namespace Box

variable {I J : Type} (X : I → FiniteSpace) (e : J ≃ I) (B : Box (fun j => X (e j)))

def reindex : Box X := by
  let r := Equiv.piCongrLeft (fun i => B.base.obj ⟶ (X i).obj) e
  let G := r B.get
  have eq (j : J) : G (e j) = B.get j := congrFun (r.symm_apply_apply _) j
  refine ⟨B.base,G,fun f => B.lift (fun j => f (e j)),?_,?_,?_⟩
  · intro A f i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [eq,B.read]
  · intro A f g h
    exact B.ext' f g fun j => by rw [← eq]; exact h _
  · intro W _ z h
    exact B.cont z fun j => by rw [← eq]; exact h _

def make [Finite I] : Box X := by
  letI := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  exact reindex X e (fin _ _).some

end Box

end SharpPeriods.Hypercover
