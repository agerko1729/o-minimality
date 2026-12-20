module

public import PeriodTheorem11
public import PeriodPfaffian

@[expose] public section

/-!
# Triangular differential systems over the geometric period structure

The base filtration that realizes Theorem 1.1 can also supply the
charges for the open domain and the differential rules of each chain.
The extension retains the sharp costs of the original period graphs.
-/

noncomputable section

namespace SharpPeriods.GeometricExtension

open SharpLN.LN SharpLN.Filtration Converse PfaffianExtension

structure Claims : Prop where
  sharp : PfaffianExtension.Conclusion Rper
  retain : ∀ B G, Common.Sharp Rper B G → ∃ A E U, ExtensionBounds Rper B A E U
  equivalent : ∀ L, GeometricLanguage.Equivalent L → ∀ n (X : Set (RealSpace n)),
    Def (adjoin L) X ↔ Def (adjoin Rper) X

theorem verified : Claims where
  sharp := PfaffianExtension.conclusion theorem11
  retain _ _ := PfaffianExtension.extend
  equivalent _ := PfaffianExtension.equivalent

end SharpPeriods.GeometricExtension
