module

public import PeriodAlgebraicBundleCovariant
public import PeriodRestriction.Modules

@[expose] public section

/-! # The intrinsic module sheaf on the small scheme site -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheaf
open CategoryTheory AlgebraicGeometry LocalPeriods LocalPeriods.LocalClass
open scoped Topology Schemes AlgebraicGeometry
variable {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X)
  [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  (k : ℕ)
theorem germ_small (x : S.left) : Small.{0} (Germ p f k x) := by
  let R := {U : S.left.Opens // x∈U}
  have sites (i : R) := Site.below (p:=p) (f:=f) x i.val i.prop
  let a := fun i => (sites i).choose
  let t : ((i : R) × (a i).Classes k) → Germ p f k x :=
    fun z => (a z.1).atPoint x (sites z.1).choose_spec.1 z.2
  apply small_of_surjective (f:=t)
  intro v
  obtain ⟨A,h,hv⟩ := Germ.has v
  let i : R := ⟨A.openSet,h⟩
  obtain ⟨w,hw⟩ := hv.smaller (sites i).choose_spec.2 (sites i).choose_spec.1
  exact ⟨⟨i,w⟩,hw⟩
attribute [local instance] germ_small
theorem section_small (V : S.left.Opens) : Small.{0} (Section p f k V) := by
  let t : Section p f k V → ∀x:V,Germ p f k x.val := Subtype.val
  exact small_of_injective (f:=t) Subtype.val_injective
attribute [local instance] section_small
abbrev Classes (V : S.left.Opens) := Shrink.{0} (Section p f k V)
abbrev lift (V : S.left.Opens) : Classes p f k V ≃ₗ[Γ(S.left,V)] Section p f k V :=
  Shrink.linearEquiv _ _

end SharpPeriods.AlgebraicBundleSheaf


end

/-! ## Restriction of universes for small sheaves of modules -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheaf
namespace Size
open CategoryTheory Opposite
variable {C : Type} [SmallCategory C] {R : Cᵒᵖ ⥤ RingCat.{0}}
  (P : PresheafOfModules.{1} R) [∀U,Small.{0} (P.obj U)]
abbrev H (U : Cᵒᵖ) := Shrink.{0} (P.obj U)
abbrev lift (U : Cᵒᵖ) : H P U ≃ₗ[R.obj U] P.obj U := Shrink.linearEquiv _ _
def project {U V : Cᵒᵖ} (i : U ⟶ V) (z : H P U) : H P V :=
  (lift P V).symm (P.map i (lift P U z))
theorem read {U V : Cᵒᵖ} (i : U ⟶ V) (z) :
    lift P V (project P i z)=P.map i (lift P U z) := (lift P V).apply_symm_apply _

def system : PresheafOfModules.{0} R where
  obj U := ModuleCat.of _ (H P U)
  map {U V} i := by
    let T := ModuleCat.of (R.obj U) (H P U)
    let W := (ModuleCat.restrictScalars (R.map i).hom).obj (ModuleCat.of (R.obj V) (H P V))
    let t : T →ₗ[R.obj U] W :=
      { toFun := project P i
        map_add' := by
          intro a b
          change project P i (a+b) = project P i a + project P i b
          apply (lift P V).injective
          rw [map_add (lift P V),read,read,read,map_add (lift P U)]
          exact map_add (P.map i).hom _ _
        map_smul' := by
          intro a b
          change project P i (a • b) = R.map i a • project P i b
          apply (lift P V).injective
          rw [map_smul (lift P V),read,read,map_smul (lift P U)]
          exact map_smul (P.map i).hom _ _ }
    exact ModuleCat.ofHom (X:=T) (Y:=W) t
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    change project P (𝟙 U) z=z
    apply (lift P U).injective
    rw [read]
    exact ConcreteCategory.congr_hom (P.map_id U) (lift P U z)
  map_comp {U V W} i j := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    change project P (i ≫ j) z=project P j (project P i z)
    apply (lift P W).injective
    rw [read,read,read]
    exact ConcreteCategory.congr_hom (P.map_comp i j) (lift P U z)

def recover : ((system P).presheaf ⋙ forget AddCommGrpCat ⋙ uliftFunctor.{1,0}) ≅ (P.presheaf ⋙ forget AddCommGrpCat) :=
  NatIso.ofComponents (fun U => (Equiv.ulift.trans (lift P U).toEquiv).toIso)
    (by intro U V i; ext z; exact read P i z.down)

variable {J : GrothendieckTopology C} {A : Sheaf J RingCat.{0}}
def resize (M : SheafOfModules.{1} A) [∀U,Small.{0} (M.val.obj U)] : SheafOfModules.{0} A where
  val := system M.val
  isSheaf := by
    apply (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget AddCommGrpCat ⋙ uliftFunctor.{1,0})).mpr
    apply (Presheaf.isSheaf_of_iso_iff (recover M.val)).mpr
    exact (Presheaf.isSheaf_iff_isSheaf_comp J M.val.presheaf (forget AddCommGrpCat.{1})).mp M.isSheaf
end Size
end SharpPeriods.AlgebraicBundleSheaf


end

/-! ## Identification on all Zariski opens -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheaf
open CategoryTheory AlgebraicGeometry LocalPeriods LocalPeriods.LocalClass
open scoped Topology Schemes AlgebraicGeometry
variable {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X)
  [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  (k : ℕ)
local instance small (U : (S.left.Opens)ᵒᵖ) : Small.{0} ((modules p f k).val.obj U) := section_small p f k U.unop
def source : S.left.Modules := Size.resize (modules p f k)

abbrev read (V : S.left.Opens) : Γ(source p f k,V) ≃ₗ[Γ(S.left,V)] Section p f k V :=
  Size.lift (modules p f k).val (Opposite.op V)
theorem cut {V W:S.left.Opens} (i : W≤V) (z : Γ(source p f k,V)) :
    read p f k W (AlgebraicBundle.Stalk.cut (source p f k) i z) = restrict (read p f k V z) i :=
  Size.read (modules p f k).val (homOfLE i).op z
end SharpPeriods.AlgebraicBundleSheaf
