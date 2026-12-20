module

public import PeriodAnalyticComparison.Faithful

@[expose] public section

/-!
# Agreement of the original derived comparison maps
-/

namespace SharpPeriods.AnalyticComparison

open Set Function Filter CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicBundle GeometricPeriods GeometricComparison HodgeBundles HodgeComparison HodgeSheaf AnalyticDR

set_option autoImplicit false

noncomputable section

/-!
## Compatibility with the actual Betti sheaf isomorphisms
-/

section acSquare

open scoped Classical Topology AlgebraicGeometry Schemes
attribute [local instance] HasDerivedCategory.standard
open Opposite TopologicalSpace
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {D E : Image P} {f : D.M ⟶ E.M}
  (h : Matches E D f) (hf : RationalMorphism.Flat E.F D.F f)
include h in
theorem solution_square :
    (sheafIso D.F D.comparison).hom ≫ solutionMap hf = (sheafIso E.F E.comparison).hom := by
  refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
  refine ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
  apply Rule.ext (HodgeSheaf.solutions E.F)
  intro x hx
  have hd := RelativeBetti.Local.agrees_on_sections P.p P.i P.degree P.stable D.F D.comparison s hx
  have he := RelativeBetti.Local.agrees_on_sections P.p P.i P.degree P.stable E.F E.comparison s hx
  exact (congrArg (Map.fiber f x) hd.symm).trans ((MixedComparison.intertwines h x _).trans he)

include h in
theorem square :
    (unshift D.F D.comparison).hom ≫ DerivedCategory.Q.map (chain hf) = (unshift E.F E.comparison).hom := by
  apply derived_square
  apply (cancel_mono (AnalyticDR.homology E.F).hom).mp
  rw [Category.assoc,degree_zero,← Category.assoc]
  exact solution_square h hf

end acSquare

/-!
## Agreement of the original derived comparison maps
-/

section acDerived

open scoped Classical Topology AlgebraicGeometry Schemes
open Opposite TopologicalSpace
variable {S : Schemes.Space} {M N : S.left.Modules} {F : Connection M} {G : Connection N} {f : M ⟶ N}
variable (h : RationalMorphism.Flat G F f) {x : Points S}
variable [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
attribute [local instance] HasDerivedCategory.standard

theorem undo (F : Connection M) {B : Sheaves S} {d : ℤ} (e : AnalyticDR.Realizes F B d) :
    (shiftFunctor _ d).map (unshift F e).hom = e.hom := Functor.map_preimage _ _

variable {P : Pair S} {D E : Image P} {A : D.M ≅ E.M} (h : IsComparison E D A)

theorem derived : (unshift D.F D.comparison).hom ≫ DerivedCategory.Q.map (chain h.2.1) =
    (unshift E.F E.comparison).hom := square h.1.1 h.2.1

theorem shifted (d : ℤ) :
    (shiftFunctor _ d).map (unshift D.F D.comparison).hom ≫
      (shiftFunctor _ d).map (DerivedCategory.Q.map (chain h.2.1)) =
      (shiftFunctor _ d).map (unshift E.F E.comparison).hom := by
  rw [← Functor.map_comp,derived h]

theorem original :
    D.comparison.hom ≫ (shiftFunctor _ D.shift).map (DerivedCategory.Q.map (chain h.2.1)) =
      (shiftFunctor _ D.shift).map (unshift E.F E.comparison).hom := by
  rw [← undo D.F D.comparison,shifted h]

end acDerived

end
end SharpPeriods.AnalyticComparison
