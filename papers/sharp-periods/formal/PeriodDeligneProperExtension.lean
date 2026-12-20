module

public import PeriodDeligneLocalCurve
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

@[expose] public section

/-! # The generic restriction of a partial map -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProperExtension
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
open Scheme
variable {X Y S:Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (f:X.PartialMap Y)
abbrev generic (X:Scheme.{0}) [AlgebraicGeometry.IsIntegral X] : X := genericPoint X
abbrev through (x:X) : Spec X.functionField⟶Spec (X.presheaf.stalk x) :=
  Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField))

theorem source (x:X) : through x ≫ X.fromSpecStalk x=X.fromSpecStalk (generic X) := by
  exact SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes trivial)

theorem eval {x:X} (h:x∈f.domain) : through x ≫ f.fromSpecStalkOfMem h=f.fromFunctionField := by
  have g : generic X∈f.domain := (genericPoint_specializes x).mem_open f.domain.2 h
  change through x ≫ f.domain.fromSpecStalkOfMem x h ≫ f.hom =
    f.domain.fromSpecStalkOfMem (generic X) g ≫ f.hom
  rw [←Category.assoc]
  congr 1
  rw [←cancel_mono f.domain.ι,Category.assoc]
  simp [source]

theorem target (p:X⟶S) (q:Y⟶S) (a:f.hom≫q=f.domain.ι≫p) :
    f.fromFunctionField ≫ q=X.fromSpecStalk (generic X) ≫ p := by
  change (_≫f.hom)≫q=_
  rw [Category.assoc,a,←Category.assoc]
  simp
end SharpPeriods.DeligneProperExtension


end

/-! ## Valuative extension and spreading over each stalk -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProperExtension
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
open Scheme
variable {X Y S:Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (f:X.PartialMap Y)
variable (p:X⟶S) (q:Y⟶S) [IsProper q] (a:f.hom≫q=f.domain.ι≫p)
include a in
theorem regular (x:X) [ValuationRing (X.presheaf.stalk x)] : x∈f.toRationalMap.domain := by
  let V : ValuativeCommSq q := @ValuativeCommSq.mk _ _ q _ (X.presheaf.stalk x).commRing
    (inferInstanceAs (IsDomain (X.presheaf.stalk x))) inferInstance X.functionField inferInstance
    (stalkFunctionFieldAlgebra X x) (inferInstanceAs (IsFractionRing (X.presheaf.stalk x) X.functionField))
    f.fromFunctionField (X.fromSpecStalk x≫p)
    ⟨(target f p q a).trans ((congrArg (· ≫ p) (source x).symm).trans (Category.assoc _ _ _))⟩
  have v : IsProper q := inferInstance
  rw [IsProper.eq_valuativeCriterion] at v
  have := ValuativeCriterion.existence v.1.1.1 V
  let φ : Spec (X.presheaf.stalk x) ⟶ Y := V.commSq.lift
  have b : φ≫q=X.fromSpecStalk x≫p := V.commSq.fac_right
  let g := PartialMap.ofFromSpecStalk p q φ b
  have u : x∈g.domain := PartialMap.mem_domain_ofFromSpecStalk p q φ b
  have e : g.fromSpecStalkOfMem u=φ := PartialMap.fromSpecStalkOfMem_ofFromSpecStalk p q φ b
  apply RationalMap.mem_domain.mpr
  refine ⟨g,u,RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
  change g.fromFunctionField=f.fromFunctionField
  rw [←eval g u,e]
  exact V.commSq.fac_left
end SharpPeriods.DeligneProperExtension


end

/-! ## Gluing the proper extension of a partial scheme map -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProperExtension
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
open Scheme
variable {X Y S:Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (f:X.PartialMap Y)
variable (p:X⟶S) (q:Y⟶S) [S.IsSeparated] [Y.IsSeparated] [IsProper q] (a:f.hom≫q=f.domain.ι≫p)
include a in
theorem global (d:∀x:X,ValuationRing (X.presheaf.stalk x)) :
    ∃!z:X⟶Y,z≫q=p ∧ f.domain.ι≫z=f.hom := by
  let g := f.toRationalMap.toPartialMap
  have u : ∀x:X,x∈g.domain := fun x => regular f p q a x
  have : IsIso g.domain.ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by
    rw [Scheme.Opens.opensRange_ι];exact top_unique (fun x _ => u x))
  have : IsDominant f.domain.ι := ⟨by rw [DenseRange,Opens.range_ι];exact f.dense_domain⟩
  let z := inv g.domain.ι ≫ g.hom
  have t : f.domain.ι≫z=f.hom := by
    let h : f.domain≤g.domain := f.le_domain_toRationalMap
    unfold z
    rw [←X.homOfLE_ι h,Category.assoc,IsIso.hom_inv_id_assoc]
    exact f.toPartialMap_toRationalMap_restrict
  have e : z≫q=p := by
    apply ext_of_isDominant_of_isSeparated (Limits.terminal.from S) (Limits.terminal.hom_ext _ _) f.domain.ι
    rw [←Category.assoc,t,a]
  exact ⟨z,⟨e,t⟩,fun y h => ext_of_isDominant_of_isSeparated q (h.1.trans e.symm)
    f.domain.ι (h.2.trans t.symm)⟩
end SharpPeriods.DeligneProperExtension


end

/-! ## Extension of complex scheme maps across missing points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProperExtension
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
open Scheme
variable {X Y S:Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (f:X.PartialMap Y)
open Schemes
variable {A B C:Space} [AlgebraicGeometry.IsIntegral A.left]
    (i:C⟶A) [IsOpenImmersion i.left] [Nonempty C.left]
theorem equal [IsSeparated B.hom] {g j:A⟶B} (e:i≫g=i≫j) : g=j := by
  have : IsDominant i.left := ⟨i.left.opensRange.isOpen.dense (range_nonempty _)⟩
  exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated B.hom (g.w.trans j.w.symm)
    i.left (congrArg Over.Hom.left e))

theorem extend [SmoothOfRelativeDimension 1 A.hom] [IsProper B.hom] (g:C⟶B) :
    ∃!j:A⟶B,i≫j=g := by
  have : B.left.IsSeparated := ⟨by
    rw [←Limits.terminal.comp_from B.hom]
    infer_instance⟩
  let e := i.left.isoOpensRange
  let r : A.left.PartialMap B.left :=
    ⟨i.left.opensRange,i.left.opensRange.isOpen.dense (range_nonempty _),e.inv≫g.left⟩
  have u : e.hom≫r.domain.ι=i.left := i.left.isoOpensRange_hom_ι
  have h : r.hom≫B.hom=r.domain.ι≫A.hom := by
    change (e.inv≫g.left)≫B.hom=_
    rw [Category.assoc,g.w,←i.w,←cancel_epi e.hom,Iso.hom_inv_id_assoc,←Category.assoc,u]
  obtain ⟨j,⟨a,b⟩,_⟩ := global r A.hom B.hom h (DeligneLocalCurve.stalk (X:=A))
  let v : A⟶B := Over.homMk j a
  have t : i≫v=g := by
    apply Over.OverMorphism.ext
    change i.left≫j=g.left
    rw [←u,Category.assoc,b,show r.hom=e.inv≫g.left from rfl,Iso.hom_inv_id_assoc]
  exact ⟨v,t,fun _ s => equal i (s.trans t.symm)⟩

structure Claims : Prop where
  extension : ∀(X Y U:Space) [AlgebraicGeometry.IsIntegral X.left]
    [SmoothOfRelativeDimension 1 X.hom] [IsProper Y.hom]
    (i:U⟶X) [IsOpenImmersion i.left] [Nonempty U.left] (g:U⟶Y),∃!f:X⟶Y,i≫f=g

theorem verified : Claims := ⟨fun _ _ _ _ _ _ i _ _ => extend i⟩
end SharpPeriods.DeligneProperExtension
