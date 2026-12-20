module

public import PeriodDiagramKatz.Patch
public import PeriodWeylKatz.Criterion

@[expose] public section

/-!
# The intrinsic connecting map on ordinary finite affine diagrams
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
theorem transfer (ha : ∀ j, Global (patch c (T.patch j)).connection) :
    Global (T.connection c) :=
  diagram (T.absolute c) F hD ha

variable {T} [CharZero L] [Algebra ℂ L] (o : Coframe.Ordinary T)
  (Q : Coframe.Coordinates ℂ L (Fin n)) (hQ : Extends Q.calculus ordinary)

include F hQ in
/-- Transfer through the canonical isomorphism to the algebraic
exterior powers of Kähler differentials. -/
theorem intrinsic (ht : Global (T.connection Q.commuting)) : Global (o.connection Q) := by
  let e := (o.model Q.commuting).cohomology
  exact subspace F hQ ⟨e.toLinearMap, Coframe.transport_apply _ _⟩ e.injective ht

include F hQ in
theorem ordinary_of_weyl (ha : ∀ j, WeylKatz.Origin (patch Q.commuting (T.patch j)).connection) :
    Global (o.connection Q) := by
  refine intrinsic F o Q hQ (transfer T F hQ Q.commuting fun j => ?_)
  have := finite Q.commuting (T.patch j) (o j)
  let E := (Module.finBasis L (patch Q.commuting (T.patch j)).groups.Cohomology).equivFun
  exact ⟨_,E,(ha j).arithmetic E F hQ⟩

end SharpPeriods.DiagramKatz
