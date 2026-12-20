module

public import PeriodHodgeDecomposition.Variation

@[expose] public section

/-!
# Local quasi-unipotence from bilinear polarizations on the weight quotients
-/

noncomputable section

open Set Filter Function Module Matrix SharpPeriods.Exponential
open scoped Classical Topology Matrix.Norms.Operator ComplexOrder

namespace SharpPeriods.Hodge.Decomposition

open AlgebraicGeometry AlgebraicBundle HodgeBundles HodgeComparison
open scoped AlgebraicGeometry Schemes

structure Claims : Prop where
  decomposition : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (n : ℕ) (S : HodgeStructure V n),
    Bijective S.pure.sum
  projections : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (l : ℕ) (L : Filtered V l) (d : Fin l → ℕ), Decomposed L d → L.Polarizable d
  mixed : ∀ (X : Schemes.Space) [AlgebraicGeometry.Smooth X.hom] (M : X.left.Modules)
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M)
    (V : Schemes.Point X → Type) [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    (A : Hodge.Germs V) (C : Comparison A F) (l : ℕ) (d : Fin l → ℕ)
    (B : Bifiltered F d), Graded C B → Hodge.LatticeSystem A →
      AlgebraicBundle.Quasi F ∧ (RegularSingular F → Rational F)

theorem verified : Claims where
  decomposition _ _ _ _ S := ⟨S.pure.inj,S.pure.onto⟩
  projections _ _ _ _ _ L _ := decomposed L
  mixed _ _ _ _ _ _ _ _ _ _ _ _ _ _ P T := ⟨P.quasi T,P.rational T⟩

end SharpPeriods.Hodge.Decomposition
