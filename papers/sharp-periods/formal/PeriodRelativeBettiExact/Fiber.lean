module

public import PeriodRelativeBettiExact.Operations
public import PeriodPerverseMorphisms.Intrinsic

@[expose] public section

/-!
# Identifying the stalk action of the actual cochain connecting map
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite HomologicalComplex
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {S : Schemes.Space} [Smooth S.hom]

namespace Position
variable (P : Position S) (h : Local.Stable P.space)

def pair : GeometricPeriods.Pair S := ⟨P.X,P.Y,P.p,P.i,P.k,h⟩

abbrev st (x : Schemes.Point S) := TopCat.Presheaf.stalkFunctor (X := Image.space S) Rational.ModQ x

theorem unit_iso (x : Schemes.Point S) : IsIso ((st x).map P.unit) := by
  let _ : IsIso ((st x).map (toSheafify (Family.J (Schemes.Point S)) P.pre)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (X := Image.space S) x _ _
  let _ : IsIso P.model.inv.hom := inferInstanceAs (IsIso ((Rational.inc _).map P.model.inv))
  rw [unit,Functor.map_comp]
  infer_instance

private theorem regroup {C : Type*} [Category C] {U V W X Y : C}
    (a : U ⟶ V) (b : V ⟶ W) (c : W ⟶ X) (d : X ⟶ Y) :
    a ≫ b ≫ c ≫ d = (a ≫ b ≫ c) ≫ d := by simp only [Category.assoc]

private theorem cancel {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {U V W : C} {X : D} (a : U ≅ V) (b : V ⟶ W) (k : U ⟶ W) (l : X ⟶ F.obj V)
    (h : k = a.hom ≫ b) : (l ≫ F.map a.inv) ≫ F.map k = l ≫ F.map b := by
  rw [h,Category.assoc,← Functor.map_comp,Iso.inv_hom_id_assoc]

theorem agrees : P.unit ≫ (LocalSystem.rational P.p P.i P.k h).hom.hom = LocalSystem.onOpens P.k P.space := by
  let N := LocalSystem.neighborhoodIso P.space P.k h (contracts_scheme S)
  have e : (LocalSystem.rational P.p P.i P.k h).hom = P.model.hom ≫ N.hom :=
    regroup (Rational.schemeCohomology P.p P.i P.k).hom
      ((homologyFunctor (ShQ S) _ P.k).map (LocalSystem.tubeSheaves P.p P.i).inv)
      (LocalSystem.neighborhood P.space P.k).hom N.hom
  exact (cancel (Rational.inc (Image.space S)) P.model N.hom _ _ e).trans (LocalSystem.unit P.space P.k)

def germ {U : Opens (Schemes.Point S)} {x : Schemes.Point S} (hx : x ∈ U) (v : P.pre.obj (op U)) :
    Coefficients.stalk (P.pair h) x :=
  (Coefficients.higher (P.pair h)).presheaf.germ U x hx (P.unit.app (op U) v)

theorem onto (x : Schemes.Point S) (v : Coefficients.stalk (P.pair h) x) :
    ∃ (U : Opens (Schemes.Point S)) (hx : x ∈ U) (z : P.pre.obj (op U)), P.germ h hx z = v := by
  obtain ⟨w,hw⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp (P.unit_iso x)).2 v
  obtain ⟨U,hx,z,rfl⟩ := TopCat.Presheaf.exists_germ_eq (X := Image.space S) P.pre w
  exact ⟨U,hx,z,(TopCat.Presheaf.stalkFunctor_map_germ_apply (X := Image.space S) U x hx P.unit z).symm.trans hw⟩

theorem value {U : Opens (Schemes.Point S)} {x : Schemes.Point S} (hx : x ∈ U) (v : P.pre.obj (op U)) :
    Coefficients.fiber (P.pair h) x (P.germ h hx v) = P.restrict hx v := by
  apply (Scalar.identify ℚ _ _).injective
  apply Scalar.injective
  change Scalar.includeQ _ _ (Coefficients.fiber (P.pair h) x (P.germ h hx v)) = Scalar.includeQ _ _ (P.restrict hx v)
  rw [Coefficients.representative]
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (P.agrees h) (op U)) v
  exact (Coefficients.eval_germ (P.pair h) hx _).trans ((congrArg
    (fun s : LocalSystem.sections P.space P.k U => s.val.val x) he).trans (LocalSystem.onOpen_value _ _ _ hx v))

end Position

namespace Operation
variable {P Q : Position S} (f : Operation P Q) (hp : Local.Stable P.space) (hq : Local.Stable Q.space)

abbrev mapQ : Coefficients.higher (P.pair hp) ⟶ Coefficients.higher (Q.pair hq) := f.higher

theorem reads (x : Schemes.Point S) (v : Coefficients.stalk (P.pair hp) x) :
    Coefficients.fiber (Q.pair hq) x (PerverseMorphisms.onStalk (f.mapQ hp hq) x v) =
      f.fiber x (Coefficients.fiber (P.pair hp) x v) := by
  obtain ⟨U,hx,v,rfl⟩ := P.onto hp x v
  have he : PerverseMorphisms.onStalk (f.mapQ hp hq) x (P.germ hp hx v) =
      Q.germ hq hx (f.map.app (op U) v) := by
    apply (TopCat.Presheaf.stalkFunctor_map_germ_apply (X := Image.space S) U x hx f.higher.hom _).trans
    exact congrArg ((Coefficients.higher (Q.pair hq)).presheaf.germ U x hx)
      (ConcreteCategory.congr_hom (NatTrans.congr_app f.commutes (op U)) v)
  rw [he,Position.value,Position.value]
  exact ConcreteCategory.congr_hom (f.compatible hx) v

end Operation

end SharpPeriods.RelativeBetti.LongExact
