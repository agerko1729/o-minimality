module

public import PeriodGeometricEvaluation
public import PeriodGeometricDiagram.Equation

@[expose] public section

/-!
# Encoding algebraic diagrams by their affine coordinate rings
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (B : Rings K G)

abbrev algebras : Hartshorne.Algebras G K where
  ring := B.R
  ideal _ := ⊥
  map := B.map
  along _ _ _ := bot_le
  weight i j e := algebraMap ℂ K (G.weight i j e)

theorem constant : AffineRings.Constant (algebras B) := fun _ _ _ => rfl

theorem cancel : (algebras B).Cancel := by
  intro i j
  have he := B.through i j (fun f => Finsupp.single f (1 : K))
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  rw [Finsupp.smul_single,Algebra.smul_def,map_mul,mul_one,mul_comm]

variable (S : Emb K) (E : B.Presentation)

abbrev layout : AffineRings.Layout (algebras B) := ⟨S,E⟩

abbrev realization := (layout B S E).realize (constant B)

end SharpPeriods.GeometricIntegrals
