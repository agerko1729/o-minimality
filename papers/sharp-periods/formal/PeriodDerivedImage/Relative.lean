module

public import PeriodDerivedImage.Push
public import PeriodDerivedImage.Triangle

@[expose] public section

/-!
# Direct image of the relative cone
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.DerivedImage

variable {X Y : TopCat.{0}}

attribute [local instance] HasDerivedCategory.standard
variable (f : X ⟶ Y)

variable {A B : Sh X} (g : A ⟶ B)

/-- The complex Cone(`g`)[-1] belongs to the bounded below
derived category, with the first sheaf in degree zero. -/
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

def exactImage {S : ShortComplex (Sh X)} (h : S.ShortExact) (K : Complex X) (u : Flasque K.obj)
    (e : (Q X).obj (single S.X₁) ≅ (Q X).obj K) :
    relativeImage f S.g ≅ (Q Y).obj ((raw f).obj K) :=
  (R f).mapIso ((toPlus (K := single S.X₁) (L := relative S.g) (coneIso h)).symm ≪≫ e) ≪≫
    (computes f K u).symm

def kernelRow := ShortComplex.mk (kernel.ι g) g (kernel.condition g)

theorem kernel_short [Epi g] : (kernelRow g).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel g))
    (inferInstanceAs (Mono (kernel.ι g))) (inferInstanceAs (Epi g))

/-- For an epimorphism of sheaves, any bounded below flasque
resolution of its kernel computes the derived direct image of
the shifted cone. -/
def kernelImage [Epi g] (K : Complex X) (u : Flasque K.obj)
    (r : (atZero _).obj (kernel g) ⟶ K.obj) [hr : QuasiIso r] :
    relativeImage f g ≅ (Q Y).obj ((raw f).obj K) := by
  let e := @asIso _ _ _ _ (DerivedCategory.Q.map r) ((DerivedCategory.isIso_Q_map_iff_quasiIso (Sh X) r).mpr hr)
  exact exactImage f (kernel_short g) K u
    (toPlus (K := single (kernel g)) (L := K) e)

end SharpPeriods.DerivedImage
