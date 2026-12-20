module

public import PeriodRelativeBettiRational.Extend
public import PeriodRelativeBettiRational.Restrict
public import PeriodRelativeBettiRational.Retract

@[expose] public section

/-!
# The rational relative derived image from a split complex resolution
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits ComplexShape
open DerivedImage (atZero cone coneIso)
attribute [local instance] HasDerivedCategory.standard

variable {X Y : TopCat.{0}} (f : X ⟶ Y)
variable {A B : Sh X} (g : A ⟶ B)

def relative : Complex X := by
  have : (CochainComplex.mappingCone ((atZero _).map g)).IsStrictlyGE (-1) :=
    CochainComplex.isStrictlyGE_mappingCone ((atZero _).map g) 0 0 (-1)
  exact ⟨cone g, 0, CochainComplex.isStrictlyGE_shift _ (-1) (-1) 0 (add_zero _)⟩

def single (A : Sh X) : Complex X :=
  ⟨(atZero _).obj A, 0, inferInstance⟩

abbrev relativeImage : Derived Y := (R f).obj ((Q X).obj (relative g))

def toPlus {K L : Complex X} (e : DerivedCategory.Q.obj K.obj ≅ DerivedCategory.Q.obj L.obj) :
    (Q X).obj K ≅ (Q X).obj L :=
  DerivedCategory.Plus.ι.preimageIso ((DerivedCategory.Plus.QCompιIso _).app K ≪≫
    e ≪≫ ((DerivedCategory.Plus.QCompιIso _).app L).symm)

def kernelRow := ShortComplex.mk (kernel.ι g) g (kernel.condition g)

theorem kernel_short [Epi g] : (kernelRow g).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel g))
    (inferInstanceAs (Mono (kernel.ι g))) (inferInstanceAs (Epi g))


variable (K : CochainComplex (Sh X) ℕ)
abbrev onNat := (push f).mapHomologicalComplex (.up ℕ)
abbrev forgetN (X : TopCat.{0}) := (forget X).mapHomologicalComplex (.up ℕ)
abbrev atNatZero (X : TopCat.{0}) := HomologicalComplex.single (Sh X) (.up ℕ) 0

abbrev cohomology (X : TopCat.{0}) (k : ℤ) : Derived X ⥤ Sh X :=
  DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor _ k

def positiveCohomology (k : ℕ) :
    (cohomology X k).obj ((Q X).obj (positive K)) ≅ K.homology k :=
  (DerivedCategory.homologyFunctor _ (k : ℤ)).mapIso
    ((DerivedCategory.Plus.QCompιIso _).app (positive K)) ≪≫
  (DerivedCategory.homologyFunctorFactors _ (k : ℤ)).app (positive K).obj ≪≫
  K.extendHomologyIso embeddingUpNat (j := k) (j' := (k : ℤ)) rfl

def positiveQuasi {K L : CochainComplex (Sh X) ℕ} (a : K ⟶ L) [ha : QuasiIso a] :
    (Q X).obj (positive K) ≅ (Q X).obj (positive L) := by
  let b := HomologicalComplex.extendMap a embeddingUpNat
  have h : QuasiIso b := (HomologicalComplex.quasiIso_extendMap_iff a _).mpr ha
  exact toPlus (@asIso _ _ _ _ (DerivedCategory.Q.map b)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso (Sh X) b).mpr h))


variable (L : CochainComplex (DerivedImage.Sh X) ℕ)
  (a : K ⟶ (forgetN X).obj L) (b : (forgetN X).obj L ⟶ K) (h : a ≫ b = 𝟙 K)
  (fl : ∀ i, TopCat.Sheaf.IsFlasque (L.X i))

include h fl in
theorem unit_retract : IsIso ((unit f).app (positive K)) := by
  let e := plusIso (forget X) L
  let _ : IsIso ((unit f).app ((forgetPlus X).obj (positive L))) :=
    unit_forget f (DerivedImage.positive L) (DerivedImage.positive_flasque L fl)
  have : IsIso ((unit f).app (positive ((forgetN X).obj L))) :=
    natural_retract e.inv e.hom (unit f) e.inv_hom_id
  exact natural_retract (extendMap K a) (extendMap _ b) (unit f) (extend_retract _ a b h)

def kernelNat [Epi g] (r : (atNatZero X).obj (Limits.kernel g) ⟶ K) [QuasiIso r] :
    relativeImage f g ≅ (Q Y).obj (positive ((onNat f).obj K)) := by
  let c := toPlus (K := single (Limits.kernel g)) (L := relative g) (coneIso (kernel_short g))
  let d := toPlus (K := single (Limits.kernel g)) (L := positive ((atNatZero X).obj (Limits.kernel g)))
    (DerivedCategory.Q.mapIso (HomologicalComplex.extendSingleIso embeddingUpNat (Limits.kernel g) 0 0 rfl).symm)
  let _ := unit_retract f K L a b h fl
  exact (R f).mapIso (c.symm ≪≫ d ≪≫ positiveQuasi r) ≪≫ (asIso ((unit f).app (positive K))).symm ≪≫
    (Q Y).mapIso (plusIso (push f) K)

end SharpPeriods.RelativeBetti.Rational
