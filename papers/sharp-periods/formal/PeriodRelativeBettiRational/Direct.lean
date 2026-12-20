module

public import PeriodRelativeBettiRational.Sheaf
public import PeriodRelativeBettiImage.Derived

@[expose] public section

/-!
# The direct comparison on ordinary rational cochains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex

variable {X S : TopCat.{0}} (Z : Set X)

instance : PreservesFiniteLimits (preRes X) := ⟨fun _ _ _ => inferInstance⟩
instance : PreservesFiniteColimits (preRes X) := ⟨fun _ _ _ => inferInstance⟩

theorem covered_quasi (h : Image.Covered Z) : QuasiIso (into (pre Z)) := by
  have hc := Image.on_quasi _ (Image.covered_quasi Z h)
  exact quasi_retract _ _ (inclusion Z) (projection Z) ((incN X).map (incl Z))
    ((incN X).map (proj Z)) (retract Z) (by erw [← Functor.map_comp,incl_proj,CategoryTheory.Functor.map_id])
    (incl_comm Z) (proj_comm Z) (Image.exact_quasi (preRes X) _ hc)

variable (p : X ⟶ S)
abbrev direct := TopCat.Presheaf.pushforward ModQ p
instance : (direct p).Additive := ⟨rfl⟩
instance : PreservesFiniteLimits (direct p) := by
  change PreservesFiniteLimits ((Functor.whiskeringLeft _ _ ModQ).obj (Opens.map p).op)
  exact ⟨fun _ _ _ => inferInstance⟩
instance : PreservesFiniteColimits (direct p) := by
  change PreservesFiniteColimits ((Functor.whiskeringLeft _ _ ModQ).obj (Opens.map p).op)
  exact ⟨fun _ _ _ => inferInstance⟩
abbrev directN := (direct p).mapHomologicalComplex sh

def back (L : CochainComplex (Sh S) ℕ) : (sheafN S).obj ((incN S).obj L) ≅ L :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (asIso (sheafificationAdjunction (J S) ModQ).counit).app (L.X n))
    (fun _ _ _ => ((sheafificationAdjunction (J S) ModQ).counit.naturality _).symm)

def comparisonMap : (sheafN S).obj ((directN p).obj (pre Z)) ⟶ (onNat p).obj (resolved Z) :=
  (sheafN S).map ((directN p).map (into (pre Z))) ≫ (back ((onNat p).obj (resolved Z))).hom

theorem direct_quasi (h : Image.Covered Z) : QuasiIso (comparisonMap Z p) :=
  quasiIso_comp _ _ (hφ := Image.exact_quasi (sheaf S) _ (Image.exact_quasi (direct p) _ (covered_quasi Z h)))
    (hφ' := Image.iso_quasi (back ((onNat p).obj (resolved Z))))

end SharpPeriods.RelativeBetti.Rational
