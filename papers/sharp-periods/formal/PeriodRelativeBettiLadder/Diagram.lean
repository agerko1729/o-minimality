module

public import PeriodRelativeBettiLadder.Cancel
public import PeriodSchemes.Embedding

@[expose] public section

/-!
# The pair shape with algebraic and continuous arrows
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory
open scoped Schemes

namespace Ladder

variable {N : ℕ} {C : Type*} [Category.{0} C] {V : Type} [AddCommGroup V] [Module ℂ V]
  (T : Ladder N C) (i j : (shape N).Node)

/-- This identity holds even when the test distinguishes every
individual scheme arrow. It specializes both to complex points
and to pullback on rings. -/
theorem cancellation (F : (T.term j ⟶ T.term i) → V) :
    ∑ t, ∑ e : (shape N).Edge i t, ∑ u : (shape N).Edge t j,
      ((shape N).weight i t e * (shape N).weight t j u) • F (T.arrow t j u ≫ T.arrow i t e) = 0 := by
  have h := T.cancels (slot N i) (slot N j) (slot_le N i) (slot_le N j) F
  simp only [twice,sweep,action,Finset.smul_sum,smul_smul] at h
  exact h

variable (U : Ladder N TopCat.{0})

abbrev system : Diagram.System (shape N) := ⟨U.term,fun i j e => (U.arrow i j e).hom⟩

theorem cancel : U.system.Cancel := fun i j =>
  U.cancellation i j (fun f => Cycles.Chains.atom f.hom)

end Ladder

open Schemes

variable {N : ℕ} (T : Ladder N Space)

abbrev pointSpace (X : Space) := TopCat.of (Point X)

def pointMap {X Y : Space} (u : X ⟶ Y) : pointSpace X ⟶ pointSpace Y :=
  TopCat.ofHom ⟨along u,continuous_along u⟩

theorem pointMap_comp {X Y Z : Space} (u : X ⟶ Y) (v : Y ⟶ Z) :
    pointMap (u ≫ v) = pointMap u ≫ pointMap v := by
  ext x : 1
  exact congrFun (along_comp u v) x

/-- Analytic points of exactly the indicated scheme at each node. -/
abbrev Ladder.scheme : Diagram.System (shape N) where
  X j := pointSpace (T.term j)
  map i j e := (pointMap (T.arrow i j e)).hom

theorem Ladder.scheme_cancel : T.scheme.Cancel := by
  intro i j
  have h := T.cancellation i j (fun f => Cycles.Chains.atom (pointMap f).hom)
  simp only [pointMap_comp] at h
  exact h

end SharpPeriods.Hyperdescent.Pair
