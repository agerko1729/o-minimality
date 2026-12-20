module

public import PeriodPerverseMorphisms.Perverse

@[expose] public section

/-!
# The derived correspondence respects identity, composition and the full differential action
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.PerverseMorphisms

open AlgebraicBundle HodgeComparison HodgeBundles AnalyticComparison
attribute [local instance] HasDerivedCategory.standard
variable {S : Schemes.Space} [Smooth S.hom]
  {M N : S.left.Modules} [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
  {F : Connection M} {G : Connection N} {f : M ⟶ N}
open AnalyticDR DerivedCategory

variable {T : S.left.Modules} [SheafOfModules.IsLocallyFree T] [SheafOfModules.IsFiniteType T]
  {K : Connection T}

def id (F : Connection M) : Flat F F := ⟨𝟙 M,fun _ _ _ => rfl⟩

def comp (a : Flat F G) (b : Flat G K) : Flat F K :=
  ⟨a.val ≫ b.val,fun U δ s => (b.property U δ _).trans (congrArg (Map.app b.val U.val) (a.property U δ s))⟩

omit [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] in
theorem sol_id : solutionMap (id F).property = 𝟙 (Sol F) := by
  refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
  refine ModuleCat.hom_ext (LinearMap.ext fun s => HodgeSheaf.Rule.ext _ fun x _ => ?_)
  change Map.fiber (𝟙 M) x (s.val x) = s.val x
  refine LinearMap.ext fun b => congrArg (s.val x) (LinearMap.ext fun u => congrArg b ?_)
  obtain ⟨U,h,v,rfl⟩ := M.presheaf.exists_germ_eq u
  exact Map.germ _ _ h v

omit [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
  [SheafOfModules.IsLocallyFree T] [SheafOfModules.IsFiniteType T] in
theorem sol_comp (a : Flat F G) (b : Flat G K) :
    solutionMap (comp a b).property = solutionMap a.property ≫ solutionMap b.property := by
  refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
  refine ModuleCat.hom_ext (LinearMap.ext fun s => HodgeSheaf.Rule.ext _ fun x _ => ?_)
  exact MixedComparison.fiber_comp _ _ _ _

theorem dr_id : deRham (id F) = 𝟙 (DR F) := by
  apply onSol_inj
  rw [onSol_eq,sol_id,onSol,CategoryTheory.Functor.map_id,Category.id_comp,Iso.inv_hom_id]

theorem dr_comp (a : Flat F G) (b : Flat G K) : deRham (comp a b) = deRham a ≫ deRham b := by
  apply onSol_inj
  rw [onSol_eq,sol_comp,← onSol_eq,← onSol_eq]
  simp only [onSol,Functor.map_comp,Category.assoc,Iso.hom_inv_id_assoc]

open GeometricPeriods AlgebraicBundle HodgeComparison HodgeBundles AnalyticComparison PerversePeriods
variable {P Q R : GeometricPeriods.Pair S} {d : ℤ}
  (A : PerversePeriods.Realization P d) (B : PerversePeriods.Realization Q d) (C : PerversePeriods.Realization R d)

theorem linear (a : arrow A B) : AlgebraicBundleAction.Linear B.L A.L a.val :=
  (AlgebraicBundleAction.linear_iff _ _ _).mpr a.property

theorem focus_id : focus A A (id A.L.connection) = 𝟙 _ := by
  rw [focus,dr_id,CategoryTheory.Functor.map_id,Category.id_comp,Iso.hom_inv_id]

theorem focus_comp (a : arrow A B) (b : arrow B C) :
    focus A C (comp a b) = focus A B a ≫ focus B C b := by
  simp only [focus,dr_comp,Functor.map_comp,Category.assoc,Iso.inv_hom_id_assoc]

end SharpPeriods.PerverseMorphisms
