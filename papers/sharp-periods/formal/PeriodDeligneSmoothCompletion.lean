module

public import PeriodDeligneCurveCompletion
public import PeriodDeligneLocalImmersion

@[expose] public section

/-! # Nonempty overlap of any two open charts -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSmoothCompletion
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
open DeligneCurveCompletion (Completion)
variable {X Y U V:Space} [AlgebraicGeometry.IsIntegral X.left]
variable (i:U⟶X) (j:V⟶X) [IsOpenImmersion i.left] [IsOpenImmersion j.left]
   [Nonempty U.left] [Nonempty V.left]
theorem overlap : ∃(W:Space) (_:Nonempty W.left) (a:W⟶U) (b:W⟶V),
    IsOpenImmersion a.left ∧ IsOpenImmersion b.left ∧ a≫i=b≫j := by
  let T := j.left.opensRange ⊓ i.left.opensRange
  have h : (T:Set X.left).Nonempty :=
    (i.left.opensRange.isOpen.dense (range_nonempty _)).inter_open_nonempty _
      j.left.opensRange.isOpen (range_nonempty _)
  let W : Space := Over.mk (T.ι≫X.hom)
  have : Nonempty W.left := ⟨⟨_,h.choose_spec⟩⟩
  have k : range T.ι⊆range i.left := by rintro _ ⟨v,rfl⟩;exact v.prop.2
  have t : range T.ι⊆range j.left := by rintro _ ⟨v,rfl⟩;exact v.prop.1
  let a : W⟶U := Over.homMk (IsOpenImmersion.lift i.left T.ι k)
    (by rw [←i.w,←Category.assoc,IsOpenImmersion.lift_fac];rfl)
  let b : W⟶V := Over.homMk (IsOpenImmersion.lift j.left T.ι t)
    (by rw [←j.w,←Category.assoc,IsOpenImmersion.lift_fac];rfl)
  exact ⟨W,this,a,b,inferInstanceAs (IsOpenImmersion (IsOpenImmersion.lift i.left T.ι k)),
    inferInstanceAs (IsOpenImmersion (IsOpenImmersion.lift j.left T.ι t)),
    Over.OverMorphism.ext ((IsOpenImmersion.lift_fac ..).trans (IsOpenImmersion.lift_fac ..).symm)⟩
end SharpPeriods.DeligneSmoothCompletion


end

/-! ## A dense open embedding into a proper smooth curve extends over all smooth charts -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSmoothCompletion
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
open DeligneCurveCompletion (Completion)
variable {X Y U V:Space} [AlgebraicGeometry.IsIntegral X.left]
variable [SmoothOfRelativeDimension 1 X.hom]
theorem localCompletion (C:Chart X) [Nonempty (affine C.ring).left] : Completion (affine C.ring) := by
  have := DeligneLocalCurve.localRing C
  have : Smooth X.hom := PureIntrinsic.regular X
  have h : SmoothOfRelativeDimension 1 (affine C.ring).hom := by
    rw [←C.enter.w]
    exact inferInstanceAs (SmoothOfRelativeDimension (0+1) (C.enter.left≫X.hom))
  exact DeligneCurveCompletion.affine_curve C.ring (by rw [PureIntrinsic.degree,PureIntrinsic.smooth h];simp)

theorem onChart [PureIntrinsic.Projective Y] [AlgebraicGeometry.IsIntegral Y.left]
    [SmoothOfRelativeDimension 1 Y.hom] (f:X⟶Y) (i:U⟶X) [IsOpenImmersion i.left]
    [Nonempty U.left] [IsOpenImmersion (i≫f).left]
    (C:Chart X) [Nonempty (affine C.ring).left] : IsOpenImmersion (C.enter.left≫f.left) := by
  obtain ⟨Z,t,u,v,j,r,_⟩ := localCompletion C
  have : IsProper Z.hom := PureIntrinsic.proper Z
  have : IsProper Y.hom := PureIntrinsic.proper Y
  obtain ⟨W,n,a,b,d,e,h⟩ := overlap i C.enter
  have : IsOpenImmersion (b≫j).left := inferInstanceAs (IsOpenImmersion (b.left≫j.left))
  have : IsOpenImmersion (a≫i≫f).left := inferInstanceAs (IsOpenImmersion (a.left≫(i≫f).left))
  obtain ⟨g,w,_⟩ := DeligneCompactification.extend (b≫j) (a≫i≫f) (Iso.refl W)
  have : AlgebraicGeometry.IsIntegral (affine C.ring).left := isIntegral_of_isOpenImmersion C.enter.left
  have k : C.enter≫f=j≫g.hom := DeligneProperExtension.equal b (by
    rw [←Category.assoc,←h,Category.assoc,←Category.assoc b,w,Iso.refl_hom,Category.id_comp])
  have : IsIso g.hom.left := inferInstance
  rw [show C.enter.left≫f.left=j.left≫g.hom.left from congrArg Over.Hom.left k]
  infer_instance
end SharpPeriods.DeligneSmoothCompletion


end

/-! ## Completion of a separated smooth integral curve -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSmoothCompletion
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
open DeligneCurveCompletion (Completion)
variable {X Y U V:Space} [AlgebraicGeometry.IsIntegral X.left]
omit [AlgebraicGeometry.IsIntegral X.left] in
theorem contains (x:X.left) : ∃C:Chart X,x∈C.support := by
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open (mem_univ x) isOpen_univ
  exact ⟨Chart.fromOpen U hU,(show (Chart.fromOpen U hU).support=U from hU.range_fromSpec).symm ▸ hx⟩

variable [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
theorem compactification : Completion X := by
  obtain ⟨C,k⟩ := contains (Classical.arbitrary (↥X.left))
  have : Nonempty (affine C.ring).left := ⟨k.choose⟩
  obtain ⟨Y,d,b,c,i,a,_⟩ := localCompletion C
  have : IsProper Y.hom := PureIntrinsic.proper Y
  obtain ⟨f,h,_⟩ := DeligneProperExtension.extend C.enter i
  have : IsOpenImmersion (C.enter≫f).left := by rw [h];exact a
  have o : IsOpenImmersion f.left := DeligneLocalImmersion.immersion f (by
    intro x
    obtain ⟨V,t⟩ := contains x
    have : Nonempty (affine V.ring).left := ⟨t.choose⟩
    exact ⟨_,V.enter,inferInstance,onChart f C.enter V,t⟩)
  exact ⟨Y,d,b,c,f,o,DeligneCurveCompletion.missing f⟩

omit [IsSeparated X.hom] in
theorem projective [IsProper X.hom] : PureIntrinsic.Projective X := by
  obtain ⟨Y,d,b,c,i,o,_⟩ := compactification (X:=X)
  have : IsProper Y.hom := PureIntrinsic.proper Y
  obtain ⟨z,h,_⟩ := DeligneCompactification.extend (𝟙 X) i (Iso.refl X)
  have : IsIso z.hom.left := inferInstance
  obtain ⟨m,u,b⟩ := d.presentation
  exact ⟨m,z.hom≫u,inferInstanceAs (IsClosedImmersion (z.hom.left≫u.left))⟩

structure Claims : Prop where
  completion : ∀(X:Space) [AlgebraicGeometry.IsIntegral X.left] [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom],Completion X
  projective : ∀(X:Space) [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
    [IsProper X.hom],PureIntrinsic.Projective X
theorem verified : Claims := ⟨@compactification,fun _ _ _ _ => projective⟩
end SharpPeriods.DeligneSmoothCompletion
