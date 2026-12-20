module

public import PeriodRelativeBettiImage.Germs
public import PeriodRelativeBettiImage.Lift
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

@[expose] public section

/-!
# The restriction morphism between genuine constant sheaves
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf

variable (X : TopCat.{0})

abbrev scalars : Psh X := (Functor.const (Opens X)ᵒᵖ).obj C

abbrev constant : Sh X := (constantSheaf (J X) Mod).obj C

variable {X Y : TopCat.{0}} (i : Y ⟶ X)

abbrev overOpen (U : Opens X) := (Opens.map i).obj U

abbrev target : Sh X := (DerivedImage.push i).obj (constant Y)

/-- A constant is sent to the same constant over the inverse image. -/
def restriction : scalars X ⟶ (target i).presheaf :=
  (direct i).map (toSheafify (J Y) (scalars Y))

def restrict : constant X ⟶ target i :=
  (sheafify X).map (restriction i) ≫ (sheafificationAdjunction (J X) Mod).counit.app (target i)

theorem restrict_comm : toSheafify (J X) (scalars X) ≫ (restrict i).hom = restriction i := by
  let a := sheafificationAdjunction (J X) Mod
  change a.unit.app _ ≫ (inc X).map ((sheafify X).map _ ≫ a.counit.app _) = _
  rw [Functor.map_comp,← Category.assoc]
  calc
    _ = (restriction i ≫ a.unit.app _) ≫ (inc X).map (a.counit.app (target i)) :=
      congrArg (· ≫ (inc X).map (a.counit.app (target i))) (a.unit.naturality (restriction i)).symm
    _ = _ := (Category.assoc _ _ _).trans ((congrArg (restriction i ≫ ·)
      (a.right_triangle_components (target i))).trans (Category.comp_id _))

theorem restrict_value (U : Opens X) (v : ℂ) :
    (restrict i).hom.app (op U) (toLocal (scalars X) U v) = toLocal (scalars Y) (overOpen i U) v :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (restrict_comm i) (op U)) v

theorem scalar_zero (U : Opens X) (v : ℂ) :
    toLocal (scalars X) U v = 0 ↔ ∀ x ∈ U, v = 0 := by
  rw [local_zero]
  constructor
  · intro h x hx
    obtain ⟨_,_,_,eq⟩ := h x hx
    exact eq
  · intro h x hx
    exact ⟨U,hx,le_rfl,h x hx⟩

/-- Before sheafification its kernel consists of constants which
vanish whenever the open meets the image of the subspace. -/
abbrev supportPsh := Limits.kernel (restriction i)

def kernelIso : (sheafify X).obj (supportPsh i) ≅ Limits.kernel (restrict i) := by
  let e := (asIso (sheafificationAdjunction (J X) Mod).counit).app (target i)
  exact PreservesKernel.iso (sheafify X) (restriction i) ≪≫
    (kernelCompMono ((sheafify X).map (restriction i)) e.hom).symm

abbrev scalarAt (U : Opens X) := (kernel.ι (restriction i)).app (op U)

theorem scalar_inj (U : Opens X) : Function.Injective (scalarAt i U) :=
  (ModuleCat.mono_iff_injective _).mp (inferInstanceAs (Mono ((sections U).map (kernel.ι (restriction i)))))

theorem scalar_range (U : Opens X) (v : ℂ) :
    v ∈ (scalarAt i U).hom.range ↔ ∀ x ∈ overOpen i U, v = 0 := by
  let f : (Functor.const (Opens X)ᵒᵖ).obj C ⟶ (inc X).obj (target i) := restriction i
  have h := (ShortComplex.exact_kernel f).map (sections U)
  have he : (scalarAt i U).hom.range = ((restriction i).app (op U)).hom.ker :=
    h.moduleCat_range_eq_ker
  rw [he]
  exact scalar_zero _ v

end SharpPeriods.RelativeBetti.Image
