module

public import PeriodDeligneCurveCone

@[expose] public section

/-! # The coordinate algebra of a projective patch -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveCompletion
open DeligneCurveField DeligneCurveEquation DeligneCurveCoordinates DeligneCurveCone
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable {L:Type} [Field L] [Algebra ℂ L] {z:L} {m:ℕ}
def spec {A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (e:A≃ₐ[ℂ]B) : affine B≅affine A where
  hom := specMap e.toAlgHom
  inv := specMap e.symm.toAlgHom
  hom_inv_id := by
    rw [←spec_comp,show e.toAlgHom.comp e.symm.toAlgHom=AlgHom.id ℂ B by ext;simp]
    exact Over.OverMorphism.ext (Spec.map_id _)
  inv_hom_id := by
    rw [←spec_comp,show e.symm.toAlgHom.comp e.toAlgHom=AlgHom.id ℂ A by ext;simp]
    exact Over.OverMorphism.ext (Spec.map_id _)

open SmoothProj (basic)
variable (q:Fin m→L) (i:Fin m)
abbrev patch := PureProj.patch (PureCone.point q) (basic i)
abbrev enter := PureProj.enter (PureCone.grading q) (PureCone.point q) (PureCone.standard q) (basic i)
variable (u:q i≠0)
include u
omit [Algebra ℂ L] in
theorem units : ∀j∈(basic i).val,IsUnit (q j) := by
  intro j h;rw [Finset.mem_singleton.mp h];exact isUnit_iff_ne_zero.mpr u
def eval : patch q i→ₐ[ℂ]L := PureCone.affine q (basic i) (units q i u)
def ratios := Algebra.adjoin ℂ (range (fun j => q j/q i))
theorem ratio (j:Fin m) (h:i∈(basic i).val) :
    eval q i u (Proj.frac ℂ _ (basic i) j i h)=q j/q i :=
  (eq_div_iff u).mpr (PureCone.ratio q (basic i) (units q i u) j i h)

theorem image : (eval q i u).range=ratios q i := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    change eval q i u a∈ratios q i
    refine Proj.induction _ _ _ (P:=fun x => eval q i u x∈ratios q i) ?_ ?_ ?_ ?_ a
    · intro j k h;have t:=Finset.mem_singleton.mp h;subst k
      rw [ratio];exact Algebra.subset_adjoin (mem_range_self _)
    · intro c;rw [AlgHom.commutes];exact (ratios q i).algebraMap_mem c
    · intro x y a b;rw [map_add];exact (ratios q i).add_mem a b
    intro x y a b;rw [map_mul];exact (ratios q i).mul_mem a b
  apply Algebra.adjoin_le
  rintro _ ⟨j,rfl⟩
  exact ⟨_,ratio q i u j (PureProjection.mem i)⟩
def identify : patch q i≃ₐ[ℂ]ratios q i :=
  (AlgEquiv.ofInjective (eval q i u) (PureCone.injective ..)).trans (Subalgebra.equivOfEq _ _ (image q i u))
end SharpPeriods.DeligneCurveCompletion


end

/-! ## The projective curve is integral and comes with a closed embedding -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveCompletion
open DeligneCurveField DeligneCurveEquation DeligneCurveCoordinates DeligneCurveCone
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable {L:Type} [Field L] [Algebra ℂ L] {z:L} {m:ℕ}
variable (S:System z)
theorem projective : PureIntrinsic.Projective (scheme S) :=
  ⟨_,PureEmbedded.immersion S.q,PureEmbedded.installed S.q⟩
theorem integral : AlgebraicGeometry.IsIntegral (scheme S).left := by
  let U := scheme S
  let p := PureCone.point S.q
  let h := PureCone.standard S.q
  let a := PureCone.homogeneous S.q
  let b := PureCone.onto S.q
  have n : p (left S)≠0 := by
    intro r
    have := congrArg (PureCone.ev S.q) r
    rw [PureCone.evaluate,first,map_zero] at this
    exact one_ne_zero this
  let i : {j // p j≠0} := ⟨_,n⟩
  let f := PureProj.chartMap _ p h (SmoothProj.basic i.val)
  have : IsDominant f := ⟨dense_iff_inter_open.mpr (by
    rintro W hW ⟨x,hx⟩
    obtain ⟨j,y,rfl⟩ := (PureEmbedded.opens h a b).exists_eq x
    let g := PureProj.chartMap _ p h (SmoothProj.basic j.val)
    have := PureEmbedded.side j.prop
    obtain ⟨v,hv,t,rfl⟩ := PureEmbedded.meets h i.prop j.prop
    have r : Dense (g ⁻¹' range f) := (f.opensRange.isOpen.preimage g.continuous).dense ⟨t,hv⟩
    obtain ⟨w,hw,k⟩ := dense_iff_inter_open.mp r (g ⁻¹' W) (hW.preimage g.continuous) ⟨y,hx⟩
    exact ⟨g w,hw,k⟩)⟩
  have := PureEmbedded.side i.prop
  have : AlgebraicGeometry.IsReduced U.left := PureEmbedded.reduced h a b
  have t := ((IrreducibleSpace.isIrreducible_univ _).image f f.continuous.continuousOn).closure
  rw [image_univ,f.denseRange.closure_eq] at t
  have : PreirreducibleSpace U.left := ⟨t.2⟩
  have : IrreducibleSpace U.left := ⟨⟨t.1.choose⟩⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced U.left
end SharpPeriods.DeligneCurveCompletion


end

/-! ## Smoothness on the opposing normalized patches -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveCompletion
open DeligneCurveField DeligneCurveEquation DeligneCurveCoordinates DeligneCurveCone
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable {L:Type} [Field L] [Algebra ℂ L] {z:L} {m:ℕ}
variable (S:System z)
theorem near : ratios S.q (left S)=DeligneCurveField.ring z := by
  simp only [ratios,first,div_one,S.near]
theorem far : ratios S.q (right S)=DeligneCurveField.ring z⁻¹ := by
  simp only [ratios,last,S.far]
theorem smooth_patch (i:Fin S.m) (u:S.q i≠0) {w:L} (v:Parameter w)
    (h:ratios S.q i=DeligneCurveField.ring w) :
    SmoothOfRelativeDimension 1 (affine (patch S.q i)).hom := by
  let e := spec ((identify S.q i u).trans (Subalgebra.equivOfEq _ _ h))
  obtain ⟨a,b,c⟩ := v.finiteRing
  have := DeligneNormalCurve.dimension c
  have : IsIso e.inv.left := inferInstance
  rw [←e.inv.w]
  exact inferInstanceAs (SmoothOfRelativeDimension (0+1) (e.inv.left≫(affine (DeligneCurveField.ring w)).hom))

abbrev charts (v:z≠0) : (scheme S).left.OpenCover where
  I₀ := {i // i=left S ∨ i=right S}
  X i := (affine (patch S.q i.val)).left
  f i := (enter S.q i.val).left
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_,fun _ => inferInstance⟩
    have w : ∃i,i∈({left S,right S}:Set (Fin S.m)) ∧ x∈openAt S i := by
      rcases cover S v x with d|d
      · exact ⟨left S,Or.inl rfl,d⟩
      exact ⟨right S,Or.inr rfl,d⟩
    obtain ⟨i,h,t⟩ := w
    refine ⟨⟨i,h⟩,?_⟩
    change x∈(enter S.q i).left.opensRange
    unfold enter;rw [PureProj.image,SmoothProj.prod_basic]
    exact t

theorem smooth (v:Parameter z) : SmoothOfRelativeDimension 1 (scheme S).hom := by
  have : ∀ i,IsAffine ((charts S v.ne).X i) := fun i => inferInstanceAs (IsAffine (Spec (.of (patch S.q i.val))))
  apply (HasRingHomProperty.iff_of_source_openCover (P:=@SmoothOfRelativeDimension 1) (charts S v.ne)).mpr
  intro i
  apply HasRingHomProperty.appTop (@SmoothOfRelativeDimension 1)
  change SmoothOfRelativeDimension 1 ((enter S.q i.val).left≫(scheme S).hom)
  rw [(enter S.q i.val).w]
  rcases i.prop with h|h
  · rw [h]
    exact smooth_patch S _ (by rw [first];exact one_ne_zero) v (near S)
  rw [h]
  exact smooth_patch S _ (by rw [last];exact pow_ne_zero _ v.ne) v.inv (far S)
end SharpPeriods.DeligneCurveCompletion


end

/-! ## Completing the original curve by finitely many points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveCompletion
open DeligneCurveField DeligneCurveEquation DeligneCurveCoordinates DeligneCurveCone
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable {L:Type} [Field L] [Algebra ℂ L] {z:L} {m:ℕ}
abbrev Completion (U:Space) :=
  ∃(X:Space) (_:PureIntrinsic.Projective X) (_:AlgebraicGeometry.IsIntegral X.left)
    (_:SmoothOfRelativeDimension 1 X.hom) (i:U⟶X),IsOpenImmersion i.left ∧ (range (along i))ᶜ.Finite

theorem missing {U X:Space} [PureIntrinsic.Projective X] [AlgebraicGeometry.IsIntegral X.left]
    [SmoothOfRelativeDimension 1 X.hom] (i:U⟶X) [IsOpenImmersion i.left] [Nonempty U.left] :
    (range (along i))ᶜ.Finite := by
  have := PureIntrinsic.compact X
  have : Smooth X.hom := PureIntrinsic.regular X
  have r : (range i.left)ᶜ≠univ := by
    intro r
    let t := Classical.arbitrary (↥U.left)
    have h : i.left t∈(range i.left)ᶜ := by rw [r];trivial
    exact h (mem_range_self t)
  refine Set.Finite.of_finite_image (f:=origin) ?_ origin_injective.injOn
  refine (DelignePunctures.closed i.left.opensRange.isOpen.isClosed_compl r).subset ?_
  rintro _ ⟨x,h,rfl⟩
  exact fun u => h ((origin_mem ..).mpr u)

variable (A:Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsDomain A] [IsIntegrallyClosed A]
theorem affine_curve (d:Algebra.trdeg ℂ A=1) : Completion (affine A) := by
  obtain ⟨z,h,⟨e⟩⟩ := DeligneCurveField.model (L:=FractionRing A) A d
  obtain ⟨S⟩ := system h
  have a := integral S
  have b := projective S
  have c := smooth S h
  let i := left S
  have v : S.q i≠0 := by rw [first];exact one_ne_zero
  let f := spec (((identify S.q i v).trans (Subalgebra.equivOfEq _ _ (near S))).trans e.symm)
  have : IsIso f.hom.left := inferInstance
  let j := f.hom≫enter S.q i
  have u : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (f.hom.left≫(enter S.q i).left))
  have : Nonempty (affine A).left := ⟨(⟨⊥,inferInstance⟩:PrimeSpectrum A)⟩
  exact ⟨scheme S,b,a,c,j,u,missing j⟩

structure Claims : Prop where
  affine : ∀(A:Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsDomain A]
    [IsIntegrallyClosed A],Algebra.trdeg ℂ A=1 → Completion (Schemes.affine A)
theorem verified : Claims := ⟨@affine_curve⟩
end SharpPeriods.DeligneCurveCompletion
