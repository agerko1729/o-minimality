module

public import PeriodRelativeBettiRational.Category

@[expose] public section

/-!
# Restriction of complex injective and flasque resolutions computes the rational pushforward
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex

section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] (F : A ⥤ B)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {K L : CochainComplex A ℤ} (f : K ⟶ L)

theorem exact_at (n : ℤ) :
    QuasiIsoAt ((F.mapHomologicalComplex (.up ℤ)).map f) n ↔ IsIso (F.map (homologyMap f n)) := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have e : homologyMap ((F.mapHomologicalComplex (.up ℤ)).map f) n ≫ ((L.sc n).mapHomologyIso F).hom =
      ((K.sc n).mapHomologyIso F).hom ≫ F.map (homologyMap f n) :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor A (.up ℤ) n).map f) F
  let α : ((F.mapHomologicalComplex (.up ℤ)).obj K).homology n ≅ F.obj (K.homology n) := (K.sc n).mapHomologyIso F
  let β : ((F.mapHomologicalComplex (.up ℤ)).obj L).homology n ≅ F.obj (L.homology n) := (L.sc n).mapHomologyIso F
  change _ ≫ β.hom = α.hom ≫ _ at e
  constructor
  · intro h
    let _ := h
    exact IsIso.of_isIso_fac_left e.symm
  · intro h
    let _ := h
    exact IsIso.of_isIso_fac_right (hh := show IsIso (α.hom ≫ F.map (homologyMap f n)) from inferInstance) e

theorem exact_quasi (h : QuasiIso f) : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f) := by
  let _ := h
  exact ⟨fun n => (exact_at F f n).mpr inferInstance⟩

end


attribute [local instance] HasDerivedCategory.standard

variable (X : TopCat.{0})

abbrev Complex := CochainComplex.Plus (Sh X)
abbrev Derived := DerivedCategory.Plus (Sh X)
abbrev Q : Complex X ⥤ Derived X := DerivedCategory.Plus.Q

abbrev forgetPlus := (forget X).mapCochainComplexPlus

def injectives : InjectiveObject (DerivedImage.Sh X) ⥤ InjectiveObject (Sh X) :=
  ObjectProperty.lift _ (InjectiveObject.ι _ ⋙ forget X) (fun I => injective X I.obj (h := I.property))

instance : (injectives X).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩

theorem forget_quasi {A B : DerivedImage.Complex X} (v : A ⟶ B) (h : CochainComplex.Plus.quasiIso _ v) :
    CochainComplex.Plus.quasiIso _ ((forgetPlus X).map v) := by
  apply (CochainComplex.Plus.quasiIso_iff _ _).mpr
  exact exact_quasi (forget X) v.hom ((CochainComplex.Plus.quasiIso_iff _ _).mp h)

variable {X} {Y : TopCat.{0}} (f : X ⟶ Y)

abbrev push := TopCat.Sheaf.pushforward ModQ f
instance : (push f).Additive := ⟨rfl⟩

abbrev raw : Complex X ⥤ Complex Y := (push f).mapCochainComplexPlus
abbrev R : Derived X ⥤ Derived Y := (push f).rightDerivedFunctorPlus
abbrev unit : raw f ⋙ Q Y ⟶ Q X ⋙ R f := (push f).rightDerivedFunctorPlusUnit

theorem q_iso {K L : Complex X} (φ : K ⟶ L) (h : CochainComplex.Plus.quasiIso _ φ) :
    IsIso ((Q X).map φ) := Localization.inverts (Q X) _ _ h

theorem unit_forget (K : DerivedImage.Complex X) (h : DerivedImage.Flasque K.obj) :
    IsIso ((unit f).app ((forgetPlus X).obj K)) := by
  obtain ⟨n,hn⟩ := K.property
  let _ := hn
  obtain ⟨I,_,g,hg⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let J := (InjectiveObject.ι (DerivedImage.Sh X)).mapCochainComplexPlus.obj I
  have hj : DerivedImage.Flasque J.obj := by
    intro i
    let _ : Injective (J.obj.X i) := (I.obj.X i).property
    exact DerivedImage.injective_flasque _
  let J' := (injectives X).mapCochainComplexPlus.obj I
  let v := (forgetPlus X).map g
  have : IsIso ((unit f).app ((forgetPlus X).obj J)) :=
    inferInstanceAs (IsIso ((unit f).app ((InjectiveObject.ι (Sh X)).mapCochainComplexPlus.obj J')))
  have := q_iso v (forget_quasi X g hg)
  have := q_iso ((raw f).map v) (forget_quasi Y _ (DerivedImage.push_plus f g h hj hg))
  have w : (unit f).app ((forgetPlus X).obj K) ≫ (R f).map ((Q X).map v) =
      (Q Y).map ((raw f).map v) ≫ (unit f).app ((forgetPlus X).obj J) := ((unit f).naturality v).symm
  exact IsIso.of_isIso_fac_right w

end SharpPeriods.RelativeBetti.Rational
