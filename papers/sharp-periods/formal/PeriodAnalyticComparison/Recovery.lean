module

public import PeriodAnalyticComparison.Rational

@[expose] public section

/-!
# Detecting agreement with the Betti pairing in the derived category
-/

namespace SharpPeriods.AnalyticComparison

open Set Function Filter CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicBundle GeometricPeriods GeometricComparison HodgeBundles HodgeComparison HodgeSheaf AnalyticDR

set_option autoImplicit false

noncomputable section

/-!
## Recovering equality on cohomology from a derived square
-/

section acRec

open scoped Classical Topology AlgebraicGeometry Schemes
attribute [local instance] HasDerivedCategory.standard
open DerivedCategory
variable {S : Schemes.Space} {B C : Sheaves S} {K L : CochainComplex (Sheaves S) ℤ} {i : ℤ}
theorem recover_degree (e : Realization K i B) (e' : Realization L i B) (t : K ⟶ L)
    (h : e.hom ≫ Q.map t = e'.hom) :
    (inDegree K i e).hom ≫ HomologicalComplex.homologyMap t i = (inDegree L i e').hom := by
  let H := homologyFunctor (Sheaves S) i
  let T := homologyFunctorFactors (Sheaves S) i
  let a := (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) i B).symm ≪≫ (T.app (placed i B)).symm
  have u : H.map (Q.map t) ≫ T.hom.app L = T.hom.app K ≫ HomologicalComplex.homologyMap t i := T.hom.naturality t
  have form (J : CochainComplex (Sheaves S) ℤ) (v : Realization J i B) :
      (inDegree J i v).hom = a.hom ≫ H.map v.hom ≫ T.hom.app J :=
    (Category.assoc _ _ _).symm
  erw [form,form,Category.assoc a.hom,Category.assoc (H.map e.hom),← u,← Category.assoc (H.map e.hom),← Functor.map_comp,h]
  rfl

end acRec

/-!
## Compatibility on fibers from agreement on solution sheaves
-/

section acEval

open scoped Classical Topology AlgebraicGeometry Schemes
open Opposite TopologicalSpace
variable {S : Schemes.Space} {M N : S.left.Modules} {F : Connection M} {G : Connection N} {f : M ⟶ N}
variable (h : RationalMorphism.Flat G F f) {x : Points S}
variable [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
variable {V : Points S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {R : Rule V} (t : R.System) (a : R.sheaf ≅ (HodgeSheaf.solutions F).sheaf)
    (b : R.sheaf ≅ (HodgeSheaf.solutions G).sheaf)

theorem agreement (e : a.hom ≫ solutionMap h = b.hom) (x : Points S) (v : V x) :
    Map.fiber f x ((HodgeSheaf.compare F t a).toDR x v) = (HodgeSheaf.compare G t b).toDR x v := by
  obtain ⟨s,hs,rfl⟩ := t.onto x v
  obtain ⟨U,hx,u,hu⟩ := t.extend hs
  have z := ConcreteCategory.congr_hom
    (congrArg (fun q : R.sheaf ⟶ (HodgeSheaf.solutions G).sheaf => q.hom.app (op U)) e) u
  have w := congrArg (fun s : (HodgeSheaf.solutions G).sections U => s.val x) z
  rw [← hu.self_of_nhds,compare_image F t a u hx,compare_image G t b u hx]
  exact w

end acEval

/-!
## Detecting agreement with the Betti pairing in the derived category
-/

section acDetect

open scoped Classical Topology AlgebraicGeometry Schemes
attribute [local instance] HasDerivedCategory.standard
open Opposite TopologicalSpace
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {D E : Image P} {f : D.M ⟶ E.M}
  (h : Matches E D f) (hf : RationalMorphism.Flat E.F D.F f)
theorem recover_solution (e : (unshift D.F D.comparison).hom ≫ DerivedCategory.Q.map (chain hf) =
    (unshift E.F E.comparison).hom) :
    (sheafIso D.F D.comparison).hom ≫ solutionMap hf = (sheafIso E.F E.comparison).hom := by
  have ht := recover_degree _ _ _ e
  change ((inDegree _ _ _).hom ≫ (AnalyticDR.homology D.F).hom) ≫ solutionMap hf =
    (inDegree _ _ _).hom ≫ (AnalyticDR.homology E.F).hom
  rw [Category.assoc,← degree_zero,← Category.assoc,ht]

theorem recover_fiber
    (e : (sheafIso D.F D.comparison).hom ≫ solutionMap hf = (sheafIso E.F E.comparison).hom)
    (x : Points S) (v : P.space.V P.degree x) : Map.fiber f x (D.identify.toDR x v) = E.identify.toDR x v := by
  let T := RelativeBetti.Local.system P.space P.degree P.stable (RelativeBetti.contracts_scheme S).joins
  let l := RelativeBetti.Local.localSystem P.p P.i P.degree P.stable
  let a := l.symm ≪≫ sheafIso D.F D.comparison
  let b := l.symm ≪≫ sheafIso E.F E.comparison
  have he : a.hom ≫ solutionMap hf = b.hom := (Category.assoc _ _ _).trans (congrArg (l.inv ≫ ·) e)
  exact agreement hf T a b he x v

theorem derived_iff (hf : RationalMorphism.Flat E.F D.F f) :
    (unshift D.F D.comparison).hom ≫ DerivedCategory.Q.map (chain hf) = (unshift E.F E.comparison).hom ↔
      Matches E D f := by
  refine ⟨fun he U a x _ c => ?_,fun h => square h hf⟩
  have hu := recover_fiber hf (recover_solution hf he) x (D.identify.sectionClass a x)
  have eqn : E.identify.sectionClass (Map.app f U a) x = D.identify.sectionClass a x := by
    apply (E.identify.toDR x).injective
    rw [← hu]
    simp only [Comparison.sectionClass,LinearEquiv.apply_symm_apply,Map.section_fiber]
  exact LinearMap.congr_fun eqn c

end acDetect

end
end SharpPeriods.AnalyticComparison
