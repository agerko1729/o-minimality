module

public import PeriodDeligneMarkedSites

@[expose] public section

/-! # A finite algebraic specialization of the generic fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMultisections
open scoped TensorProduct
variable {A B:Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B]
    (g:A→ₐ[ℂ]B) (hi:Injective g)
omit [IsDomain B] [Algebra.FiniteType ℂ A]
include hi in
theorem quotient : ∃(I:Ideal B) (_:I.IsPrime),Injective ((Ideal.Quotient.mkₐ ℂ I).comp g) ∧
    BoundaryFinite.Algebraic ((Ideal.Quotient.mkₐ ℂ I).comp g) := by
  let F:=BoundaryFinite.K A
  let : Algebra A B:=g.toRingHom.toAlgebra
  have : IsScalarTower ℂ A B:=IsScalarTower.of_algebraMap_eq fun x=>(g.commutes x).symm
  have:=Algebra.FiniteType.of_restrictScalars_finiteType ℂ A B
  let R:=F ⊗[A] B
  have m:Injective (Algebra.TensorProduct.includeLeft:F→ₐ[F]R):=Algebra.TensorProduct.includeLeft_injective hi
  have : Nontrivial R:=m.nontrivial
  obtain ⟨M,h⟩:=Ideal.exists_maximal R
  let E:= R ⧸ M
  let : Field E:=Ideal.Quotient.field M
  have : Module.Finite F E:=finite_of_finite_type_of_isJacobsonRing F E
  let f:B→ₐ[A]E:=(Ideal.Quotient.mkₐ A M).comp Algebra.TensorProduct.includeRight
  let u:=f.toRingHom
  have : (RingHom.ker u).IsPrime:=RingHom.ker_isPrime u
  refine ⟨RingHom.ker u,inferInstance,BoundaryFinite.in_field _ u.kerLift u.kerLift_injective ?_⟩
  intro x
  exact (u.kerLift_mk (g x)).trans (f.commutes x)

end SharpPeriods.DeligneMultisections


end

/-! ## Surjective finite étale multisections on smooth principal opens -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMultisections
open scoped TensorProduct
variable {A B:Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B]
    (g:A→ₐ[ℂ]B) (hi:Injective g)
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes
structure Panel (f:affine B⟶affine A) where
  r:A
  pos:r≠0
  [standard:Algebra.IsStandardSmooth ℂ (Away r)]
  [smooth:Smooth (affine (Away r)).hom]
  R:Type
  [ring:CommRing R]
  [alg:Algebra ℂ R]
  [good:Algebra.Smooth ℂ R]
  [regular:Smooth (affine R).hom]
  down:affine R⟶affine (Away r)
  [finite:IsFinite down.left]
  [etale:Etale down.left]
  onto:Function.Surjective down.left
  up:affine R⟶affine B
  square:up≫f=down≫principal r
attribute [instance] Panel.standard Panel.smooth Panel.ring Panel.alg Panel.good Panel.regular Panel.finite Panel.etale

omit [IsDomain B] in
include hi in
theorem panel : Nonempty (Panel (specMap g)) := by
  obtain ⟨I,_,t,y⟩:=quotient g hi
  let v:=Ideal.Quotient.mkₐ ℂ I
  let f:=v.comp g
  obtain ⟨a,ha,w⟩:=BoundaryFinite.open_cover f t y
  obtain ⟨b,hb,z⟩:=SpecializationStrata.generic_smooth A
  let r:=b*a
  have pos:r≠0:=mul_ne_zero hb ha
  obtain ⟨_,_,h⟩:=w r (dvd_mul_left ..) pos
  have : Algebra.IsStandardSmooth ℂ (Away r):=SmoothProj.Pair.Good.product z a
  have : Smooth (affine (Away r)).hom:=GeometricDirect.affine_smooth
  let R:=Away (f r)
  let d:=specMap (BoundaryFinite.restrict f r)
  have : Smooth (affine R).hom:=by rw [←d.w];infer_instance
  have : Algebra.Smooth ℂ R := RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P:=@Smooth)).mp this)
  refine ⟨{r:=r,pos:=pos,R:=R,down:=d,onto:=h,up:=principal (f r)≫specMap v,square:=?_}⟩
  rw [Category.assoc,←spec_comp]
  change principal (f r)≫specMap f=specMap (BoundaryFinite.restrict f r)≫principal r
  rw [principal,principal,←spec_comp,←spec_comp]
  congr 1
  ext x
  simp [BoundaryFinite.restrict,Localization.awayMapₐ,localize,IsLocalization.Away.map,IsLocalization.map_eq]

omit [IsDomain B] in
theorem over_generic (f:affine B⟶affine A) (h:(⟨⊥,inferInstance⟩:PrimeSpectrum A)∈range f.left) : Nonempty (Panel f) := by
  obtain ⟨x,h⟩:=h
  rw [←spec_recover f] at h ⊢
  apply panel
  apply (injective_iff_map_eq_zero _).mpr
  intro a t
  have v:a∈((specMap (algebraMapOf f)).left x).asIdeal:=by
    change algebraMapOf f a∈x.asIdeal
    rw [t];exact x.asIdeal.zero_mem
  rw [h] at v
  exact v

def Claims:=∀{A B:Type} [CommRing A] [CommRing B] [IsDomain A] [Algebra ℂ A] [Algebra ℂ B]
  [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B] (f:affine B⟶affine A),
    (⟨⊥,inferInstance⟩:PrimeSpectrum A)∈range f.left → Nonempty (Panel f)
theorem verified:Claims:=@over_generic
end SharpPeriods.DeligneMultisections
