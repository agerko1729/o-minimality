module

public import PeriodRelativeBettiExact.Operations

@[expose] public section

/-!
# Specialization from the actual rational higher direct image to singular cohomology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite LongExact
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {S : Schemes.Space} [LocallyOfFiniteType S.hom] (A : Position S)

abbrev pre : (Image.space S).Presheaf Rational.ModQ := A.pre
abbrev sheaf : (Image.space S).Sheaf Rational.ModQ := A.higher

abbrev st (x : Schemes.Point S) := TopCat.Presheaf.stalkFunctor (X := Image.space S) Rational.ModQ x
abbrev before (x : Schemes.Point S) := (st x).obj A.pre
abbrev stalk (x : Schemes.Point S) := (st x).obj A.higher.obj

theorem unit_iso (x : Schemes.Point S) : IsIso ((st x).map A.unit) := by
  let _ : IsIso ((st x).map (toSheafify (Family.J (Schemes.Point S)) A.pre)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (X := Image.space S) x _ _
  let _ : IsIso A.model.inv.hom := inferInstanceAs (IsIso ((Rational.inc _).map A.model.inv))
  rw [Position.unit,Functor.map_comp]
  infer_instance

def unit (x : Schemes.Point S) : before A x ≅ stalk A x :=
  let _ := unit_iso A x
  asIso ((st x).map A.unit)

def conv (x : Schemes.Point S) : A.fiber x ≃ₗ[ℚ] LocalSystem.values A.space A.k x :=
  (Scalar.identify ℚ _ _).trans (LinearEquiv.ofInjective _ (Scalar.injective _ _))

def read (x : Schemes.Point S) : before A x ⟶ A.fiber x :=
  ModuleCat.ofHom ((conv A x).symm.toLinearMap.comp (LocalSystem.toFiber A.space A.k x))

def spec (x : Schemes.Point S) : stalk A x ⟶ A.fiber x := (unit A x).inv ≫ read A x

theorem read_germ {U : Opens (Schemes.Point S)} {x : Schemes.Point S} (hx : x ∈ U) (z : A.pre.obj (op U)) :
    read A x ((pre A).germ U x hx z) = A.restrict hx z := by
  apply (conv A x).symm_apply_eq.mpr
  apply Subtype.ext
  exact (congrArg Subtype.val (LocalSystem.germ_eval A.space A.k U hx z)).trans (LocalSystem.onOpen_value _ _ _ hx z)

theorem spec_germ {U : Opens (Schemes.Point S)} {x : Schemes.Point S} (hx : x ∈ U) (z : A.pre.obj (op U)) :
    spec A x ((sheaf A).presheaf.germ U x hx (A.unit.app (op U) z)) = A.restrict hx z := by
  have he := TopCat.Presheaf.stalkFunctor_map_germ_apply (X := Image.space S) U x hx A.unit z
  have h : (unit A x).hom ≫ spec A x = read A x := Iso.hom_inv_id_assoc _ _
  exact (congrArg (spec A x) he.symm).trans
    ((ConcreteCategory.congr_hom h _).trans (read_germ A hx z))

def Good (x : Schemes.Point S) := IsIso (spec A x)

theorem iff_before (x : Schemes.Point S) : Good A x ↔ IsIso (read A x) := by
  unfold Good spec
  constructor
  · intro h
    exact IsIso.of_isIso_comp_left (unit A x).inv (read A x)
  · intro h
    infer_instance

theorem stable (h : Local.Stable A.space) (x : Schemes.Point S) : Good A x := by
  apply (iff_before A x).mpr
  rw [ConcreteCategory.isIso_iff_bijective]
  exact (conv A x).symm.bijective.comp (LocalSystem.stalk_bijective A.space A.k h (contracts_scheme S) x)

theorem compatible {B : Position S} (f : Operation A B) (x : Schemes.Point S) :
    (st x).map f.map ≫ read B x = read A x ≫ f.fiber x := by
  ext a
  obtain ⟨U,hx,v,rfl⟩ := TopCat.Presheaf.exists_germ_eq (X := Image.space S) A.pre a
  have he := TopCat.Presheaf.stalkFunctor_map_germ_apply (X := Image.space S) U x hx f.map v
  exact ((congrArg (read B x) he).trans (read_germ B hx _)).trans
    ((ConcreteCategory.congr_hom (f.compatible hx) v).trans (congrArg (f.fiber x) (read_germ A hx _).symm))

end SharpPeriods.RelativeBetti.BaseChange
