module

public import PeriodDiagramKatz.Ordinary
public import PeriodAlgebraicBundleNode.Comparison

@[expose] public section

/-!
# Unconditional global nilpotence for ordinary affine diagrams
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.DiagramKatz

open SharpPeriods.Lattice Descent Horizontal.Principal Mixed

open Cartan AlgebraicBundleForms
attribute [local instance] Coframe.termsModule seriesModule

variable {L J : Type} [Field L] [Fintype J] {B : Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra L (R j)] (T : Spread.Family L B R)
  {n d : ℕ} [Algebra (FunctionField n) L] (F : Descent.Basis (FunctionField n) L d)

variable {D : Calculus L (Fin n)} (hD : Extends D ordinary) (c : Spread.Commuting D)

include F hD in
theorem affine_node {A : Type} [CommRing A] [Algebra L A] (P : Spread.Smooth L A)
    (o : P.logarithmic = ∅) : Global (patch c P).connection := by
  let _ : Algebra ℂ L := (WeylKatz.scalar (n := n)).toAlgebra
  let _ : Algebra ℂ A := ((algebraMap L A).comp (algebraMap ℂ L)).toAlgebra
  have : IsScalarTower ℂ L A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  let Q := Coframe.finite F (fun _ => rfl) hD
  let f : AlgebraicBundleNode.Readout (Q.absolute P o) (patch c P).connection :=
    ⟨projectionMap c P,kills c P,fun i w hw => horizontal P Q o w hw i,represents c P⟩
  have := finite c P o
  let E := (Module.finBasis L (patch c P).groups.Cohomology).equivFun
  exact ⟨_,E,AlgebraicBundleNode.arithmetic Q rfl (fun _ => rfl) F P o f hD E⟩

include F hD in
/-- There is no properness, coherence of an integral model or
nilpotence hypothesis. All maps and correction terms are those
of the original algebraic diagram. -/
theorem ordinary (o : Coframe.Ordinary T) : Global (T.connection c) :=
  transfer T F hD c fun j => affine_node F hD c (T.patch j) (o j)

variable {T} [CharZero L] [Algebra ℂ L] (o : Coframe.Ordinary T)
  (Q : Coframe.Coordinates ℂ L (Fin n)) (hQ : Extends Q.calculus Horizontal.Principal.ordinary)

include F hQ in
theorem connecting : Global (o.connection Q) :=
  intrinsic F o Q hQ (ordinary T F hQ Q.commuting o)

end SharpPeriods.DiagramKatz
