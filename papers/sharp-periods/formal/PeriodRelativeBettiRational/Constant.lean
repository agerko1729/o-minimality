module

public import PeriodRelativeBettiRational.Direct

@[expose] public section

/-!
# The restriction of the rational constant sheaf
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

variable (X : TopCat.{0})

abbrev coeff := ModuleCat.of ℚ ℚ
abbrev scalars : Psh X := (Functor.const (Opens X)ᵒᵖ).obj coeff
abbrev constant : Sh X := (constantSheaf (J X) ModQ).obj coeff

def entry : scalars X ⟶ (preRes X).obj (Image.scalars X) :=
  (Functor.const (Opens X)ᵒᵖ).map (linear (U := coeff) (W := res.obj (ModuleCat.of ℂ ℂ)) Scalar.castQ)

def exit : (preRes X).obj (Image.scalars X) ⟶ scalars X :=
  (Functor.const (Opens X)ᵒᵖ).map (linear (W := coeff) (U := res.obj (ModuleCat.of ℂ ℂ)) Scalar.projectQ.toAddMonoidHom)

theorem entry_exit : entry X ≫ exit X = 𝟙 _ :=
  NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext Scalar.projectQ_cast))

def enter : constant X ⟶ (forget X).obj (Image.constant X) :=
  (sheaf X).map (entry X) ≫ ((commute X).app (Image.scalars X)).hom

def leave : (forget X).obj (Image.constant X) ⟶ constant X :=
  ((commute X).app (Image.scalars X)).inv ≫ (sheaf X).map (exit X)

theorem enter_leave : enter X ≫ leave X = 𝟙 _ := by
  unfold enter leave
  erw [Category.assoc,Iso.hom_inv_id_assoc,← Functor.map_comp,entry_exit,CategoryTheory.Functor.map_id]
  rfl

theorem exchange (P : Image.Psh X) :
    toSheafify (J X) ((preRes X).obj P) ≫ (inc X).map ((commute X).app P).hom =
      (preRes X).map (toSheafify (J X) P) :=
  sheafComposeNatTrans_fac (J X) res (sheafificationAdjunction (J X) ModC)
    (sheafificationAdjunction (J X) ModQ) P

theorem enter_fac : toSheafify (J X) (scalars X) ≫ (inc X).map (enter X) =
    entry X ≫ (preRes X).map (toSheafify (J X) (Image.scalars X)) := by
  unfold enter
  erw [Functor.map_comp,← Category.assoc]
  have he : entry X ≫ toSheafify (J X) _ = _ ≫ (inc X).map ((sheaf X).map (entry X)) :=
    toSheafify_naturality (J X) (entry X)
  erw [← he,Category.assoc,exchange]
  rfl

theorem leave_fac : (preRes X).map (toSheafify (J X) (Image.scalars X)) ≫ (inc X).map (leave X) =
    exit X ≫ toSheafify (J X) (scalars X) := by
  unfold leave
  erw [← exchange,Category.assoc,← Functor.map_comp,Iso.hom_inv_id_assoc]
  exact (toSheafify_naturality (J X) (exit X)).symm

variable {X Y : TopCat.{0}} (i : Y ⟶ X)

abbrev target : Sh X := (push i).obj (constant Y)

def restriction : scalars X ⟶ (inc X).obj (target i) :=
  (direct i).map (toSheafify (J Y) (scalars Y))

def restrict : constant X ⟶ target i :=
  ((sheafificationAdjunction (J X) ModQ).homEquiv _ _).symm (restriction i)

theorem restrict_comm : toSheafify (J X) (scalars X) ≫ (inc X).map (restrict i) = restriction i :=
  ((sheafificationAdjunction (J X) ModQ).homEquiv _ _).apply_symm_apply (restriction i)

theorem entry_comm : restriction i ≫ (inc X).map ((push i).map (enter Y)) =
    entry X ≫ (preRes X).map (Image.restriction i) := by
  exact NatTrans.ext (funext fun W => NatTrans.congr_app (enter_fac Y) (op (Image.overOpen i W.unop)))

theorem exit_comm : (preRes X).map (Image.restriction i) ≫ (inc X).map ((push i).map (leave Y)) =
    exit X ≫ restriction i := by
  exact NatTrans.ext (funext fun W => NatTrans.congr_app (leave_fac Y) (op (Image.overOpen i W.unop)))

abbrev support := Limits.kernel (restriction i)

def kernelIso : (sheaf X).obj (support i) ≅ Limits.kernel (restrict i) := by
  let e := (asIso (sheafificationAdjunction (J X) ModQ).counit).app (target i)
  exact PreservesKernel.iso (sheaf X) (restriction i) ≪≫
    (kernelCompMono ((sheaf X).map (restriction i)) e.hom).symm

end SharpPeriods.RelativeBetti.Rational
