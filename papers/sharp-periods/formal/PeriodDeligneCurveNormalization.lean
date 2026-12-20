module

public import PeriodDeligneDimensionOne
public import PeriodDeligneSmoothCurves

@[expose] public section

/-! # Affine charts of the normalized complex scheme -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveNormalization
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
open DeligneGenericNormalization (source map norm R sectionRing overSections)
open DeligneDimensionOne (Curve chart)
variable (X:Space) [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom]
abbrev normalized := Over.mk (map X.left≫X.hom)
def resolve : normalized X⟶X := Over.homMk (map X.left) rfl
instance finite : IsFinite (resolve X).left := DeligneGenericNormalization.finite
instance integral : AlgebraicGeometry.IsIntegral (normalized X).left :=
  inferInstanceAs (AlgebraicGeometry.IsIntegral (source X.left).normalization)
instance separated [IsSeparated X.hom] : IsSeparated (normalized X).hom := by
  rw [←(resolve X).w];infer_instance

variable (U:X.left.Opens) (h:IsAffineOpen U)
abbrev patch : Chart (normalized X) := chart (normalized X) _ (h.preimage (resolve X).left)
theorem square : Spec.map ((resolve X).left.app U)≫(chart X U h).enter.left =
    (patch X U h).enter.left≫(resolve X).left := by
  rw [Scheme.Hom.app_eq_appLE]
  exact IsAffineOpen.SpecMap_appLE_fromSpec _ h (h.preimage _) le_rfl
theorem tower :
    letI:Algebra ℂ (R X.left U):=(chart X U h).algebra
    letI:Algebra ℂ (sectionRing X.left U):=(patch X U h).algebra
    letI:=overSections X.left U
    IsScalarTower ℂ (R X.left U) (sectionRing X.left U) := by
  let _ : Algebra ℂ (R X.left U) := (chart X U h).algebra
  let _ : Algebra ℂ (sectionRing X.left U) := (patch X U h).algebra
  let _ := overSections X.left U
  apply DeligneDimensionOne.base
  let f : (affine (patch X U h).ring).left ⟶ (affine (chart X U h).ring).left := Spec.map ((resolve X).left.app U)
  have r : f≫(chart X U h).enter.left=(patch X U h).enter.left≫(resolve X).left := square X U h
  change f≫(affine (chart X U h).ring).hom=(affine (patch X U h).ring).hom
  rw [←(chart X U h).enter.w,←Category.assoc,r,Category.assoc,(resolve X).w,(patch X U h).enter.w]

def transition : (chart X U h).ring→ₐ[ℂ](patch X U h).ring := by
  let _ : Algebra (chart X U h).ring (patch X U h).ring := overSections X.left U
  have : IsScalarTower ℂ (chart X U h).ring (patch X U h).ring := tower X U h
  exact IsScalarTower.toAlgHom ℂ (chart X U h).ring (patch X U h).ring

theorem commutes : specMap (transition X U h)≫(chart X U h).enter=(patch X U h).enter≫resolve X :=
  Over.OverMorphism.ext (square X U h)
end SharpPeriods.DeligneCurveNormalization


end

/-! ## A finite birational comparison on the affine rings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveNormalization
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
open DeligneGenericNormalization (source map norm R sectionRing overSections)
open DeligneDimensionOne (Curve chart)
variable (X:Space) [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom]
instance finiteType : LocallyOfFiniteType (normalized X).hom := by
  rw [←(resolve X).w];infer_instance
variable (U:X.left.Opens) (h:IsAffineOpen U) [Nonempty U]
theorem normalizes : DeligneNormalization.Normalizes (transition X U h) := by
  let A := (chart X U h).ring
  let B := (patch X U h).ring
  let _ : Algebra A B := overSections X.left U
  have : IsDomain A := inferInstanceAs (IsDomain (R X.left U))
  let e : DeligneNormalAlgebra.closure A≃ₐ[A]B := DeligneGenericNormalization.affineEquiv X.left U h
  let f := DeligneNormalAlgebra.first A
  have p (x:A) : e (f x)=transition X U h x := e.commutes x
  have a := DeligneNormalAlgebra.normalizes A
  refine ⟨fun x y s => a.inj (e.injective ((p x).trans (s.trans (p y).symm))),?_,?_⟩
  · exact (finite X).finite_app U h
  intro y
  obtain ⟨i,j,hi,r⟩ := a.frac (e.symm y)
  refine ⟨i,j,hi,?_⟩
  rw [←p,←p,←e.apply_symm_apply y,←map_mul,r]

theorem chartSmooth (s:Curve X) : SmoothOfRelativeDimension 1 (affine (patch X U h).ring).hom := by
  let A := (chart X U h).ring
  let B := (patch X U h).ring
  let _ : Algebra A B := overSections X.left U
  have : IsDomain A := inferInstanceAs (IsDomain (R X.left U))
  let e : DeligneNormalAlgebra.closure A≃ₐ[A]B := DeligneGenericNormalization.affineEquiv X.left U h
  have : IsDomain B := e.symm.injective.isDomain _
  have : IsIntegrallyClosed B := DeligneGenericNormalization.closed X.left U h
  have : IsScalarTower ℂ A B := tower X U h
  have a := normalizes X U h
  have : Module.Finite A B := a.finite
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).mpr a.inj
  apply DeligneNormalCurve.normal B
  rw [←trdeg_add_eq ℂ A,trdeg_eq_zero (R:=A),add_zero,DeligneDimensionOne.localDegree X U h]
  exact s
end SharpPeriods.DeligneCurveNormalization


end

/-! ## Smoothness of the entire normalized scheme -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveNormalization
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
open DeligneGenericNormalization (source map norm R sectionRing overSections)
open DeligneDimensionOne (Curve chart)
variable (X:Space) [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom]
abbrev Index := {U:X.left.affineOpens // Nonempty U.val}
abbrev affinePatch (i:Index X) := patch X i.val.val i.val.prop
abbrev cover : (normalized X).left.OpenCover where
  I₀ := Index X
  X i := (affine (affinePatch X i).ring).left
  f i := (affinePatch X i).enter.left
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_,fun _ => inferInstance⟩
    obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open
      (mem_univ ((resolve X).left x)) isOpen_univ
    let i : Index X := ⟨⟨U,hU⟩,⟨⟨_,hx⟩⟩⟩
    refine ⟨i,?_⟩
    change x∈(patch X U hU).support
    rw [show (patch X U hU).support=(resolve X).left ⁻¹ᵁ U from Chart.support_open_eq ..];exact hx

theorem smooth (h:Curve X) : SmoothOfRelativeDimension 1 (normalized X).hom := by
  have : ∀ i,IsAffine ((cover X).X i) := fun i => inferInstanceAs (IsAffine (Spec (affinePatch X i).ring))
  apply (HasRingHomProperty.iff_of_source_openCover (P:=@SmoothOfRelativeDimension 1) (cover X)).mpr
  intro i
  apply HasRingHomProperty.appTop (@SmoothOfRelativeDimension 1)
  change SmoothOfRelativeDimension 1 ((affinePatch X i).enter.left≫(normalized X).hom)
  rw [(affinePatch X i).enter.w]
  have := i.prop
  exact chartSmooth X i.val.val i.val.prop h

structure Claims : Prop where
  smooth : ∀(X:Space) [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom], Curve X →
    SmoothOfRelativeDimension 1 (normalized X).hom
  affine : ∀(X:Space) [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom]
    (U:X.left.Opens) (h:IsAffineOpen U) [Nonempty U],DeligneNormalization.Normalizes (transition X U h)
theorem verified : Claims := ⟨@smooth,@normalizes⟩
end SharpPeriods.DeligneCurveNormalization
