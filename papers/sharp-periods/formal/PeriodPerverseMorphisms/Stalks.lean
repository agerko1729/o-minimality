module

public import PeriodPerverseMorphisms.Factor

@[expose] public section

/-!
# The original Betti to de Rham map intertwines every rational stalk morphism
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.PerverseMorphisms

open GeometricPeriods AlgebraicBundle HodgeComparison HodgeBundles AnalyticComparison PerversePeriods
attribute [local instance] HasDerivedCategory.standard
variable {S : Schemes.Space} [Smooth S.hom] {P Q R : Pair S} {d : ℤ}
  (A : Realization P d) (B : Realization Q d)

open TopologicalSpace Opposite RelativeBetti.Coefficients
local notation "T" => RelativeBetti.Image.space S
local notation "R₀" => RelativeBetti.Rational.forget T
variable {U : Opens (Schemes.Point S)} {x : Schemes.Point S} (hx : x ∈ U)
variable (f : arrow A B) (g : higher P ⟶ higher Q)

def Links := includeQ A ≫ (R₀).map (solutionMap f.property) = g ≫ includeQ B

private theorem link {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {U V W Z : C} {X Y : D} (a : U ≅ W) (b : V ≅ Z) (i : X ⟶ F.obj U) (j : Y ⟶ F.obj V)
    (t : W ⟶ Z) (v : X ⟶ Y) :
    i ≫ F.map (a.hom ≫ t ≫ b.inv) = v ≫ j ↔ (i ≫ F.map a.hom) ≫ F.map t = v ≫ j ≫ F.map b.hom := by
  rw [← cancel_mono (F.map b.hom),Functor.map_comp,Functor.map_comp]
  simp only [Category.assoc,← F.map_comp b.inv b.hom,Iso.inv_hom_id,CategoryTheory.Functor.map_id,Category.comp_id]

theorem links : Compares A B f (qMap P Q d g) ↔ Links A B f g :=
  (compares_iff A B f g).trans (link R₀ _ _ _ _ _ _)

abbrev onStalk (x : Schemes.Point S) := ((TopCat.Presheaf.stalkFunctor _ x).map g.hom).hom

def Agrees := ∀ x v, Map.fiber f.val x (toDR A.image x v) = toDR B.image x (onStalk g x v)

include hx in
theorem action (u : sourceQ P U) :
    toDR B.image x (onStalk g x ((higher P).presheaf.germ U x hx u)) =
      (represent B ((g.hom.app (op U)).hom u)).val x := by
  rw [evaluate B hx]
  exact congrArg (toDR B.image x) (TopCat.Presheaf.stalkFunctor_map_germ_apply (X := T) U x hx g.hom u)

theorem stalk_iff : Links A B f g ↔ Agrees A B f g := by
  constructor
  · intro e x v
    obtain ⟨U,h,u,rfl⟩ := (higher P).presheaf.exists_germ_eq v
    rw [← evaluate A h,action B h]
    exact congrArg (fun w : sections B U => w.val x)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun t => t.hom) e) (op U)) u)
  intro e
  refine Sheaf.hom_ext (NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)))
  refine (HodgeSheaf.solutions B.L.connection).ext fun x hx => ?_
  change Map.fiber f.val x ((represent A v).val x) = _
  exact (congrArg (Map.fiber f.val x) (evaluate A hx v)).trans ((e _ _).trans (action B hx g v))

end SharpPeriods.PerverseMorphisms
