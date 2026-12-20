module

public import PeriodDeligneIntegralDerivative
public import PeriodDeligneNormalization
public import PeriodAlgebraicBundleCoherent
public import PeriodGeometry.FractionDerivation

@[expose] public section

/-! # Finite integral closure of every affine integral complex algebra -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalAlgebra
open DeligneNormalization
variable (R:Type) [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]

abbrev closure := integralClosure R (K R)
abbrev first : R→ₐ[ℂ]closure R := IsScalarTower.toAlgHom ℂ R _
variable (P:Type) [CommRing P] [IsDomain P] [Algebra ℂ P] [IsIntegrallyClosed P] [IsNoetherianRing P]

omit [Algebra.FiniteType ℂ R] in
theorem along (f:P→ₐ[ℂ]R) (hi:Injective f) (h:f.toRingHom.Finite) : Module.Finite R (closure R) := by
  let _ := f.toRingHom.toAlgebra
  have : Module.Finite P R := h
  have : FaithfulSMul P R := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  have : CharZero P := ⟨fun m n e => Nat.cast_injective ((algebraMap ℂ P).injective (by simpa only [map_natCast] using e) : (m:ℂ)=n)⟩
  let _ := (extend f hi).toAlgebra
  have : IsScalarTower P (K P) (K R) := IsScalarTower.of_algebraMap_eq fun x => (DeligneNormalization.ext f hi x).symm
  have : FiniteDimensional (K P) (K R) := Module.Finite.of_isLocalization P R (nonZeroDivisors P)
  have : IsIntegralClosure (closure R) P (K R) :=
    {algebraMap_injective:=Subtype.val_injective
     isIntegral_iff:=by
      intro x
      constructor
      · intro hx;exact ⟨⟨x,hx.tower_top⟩,rfl⟩
      rintro ⟨y,rfl⟩
      exact isIntegral_trans y.val y.prop}
  have := IsIntegralClosure.finite P (K P) (K R) (closure R)
  exact Module.Finite.of_restrictScalars_finite P _ _
theorem finite : Module.Finite R (closure R) := by
  obtain ⟨n,f,hi,h⟩ := exists_finite_inj_algHom_of_fg ℂ R
  exact along R _ f hi h
theorem normalizes : Normalizes (first R) := by
  refine ⟨fun _ _ a => faithful R (congrArg Subtype.val a),RingHom.finite_algebraMap.mpr (finite R),fun x => ?_⟩
  obtain ⟨a,b,h,e⟩ := IsFractionRing.div_surjective R x.val
  have hb := mem_nonZeroDivisors_iff_ne_zero.mp h
  refine ⟨b,a,hb,Subtype.ext ?_⟩
  change incl R b*x.val=incl R a
  rw [←e,mul_div_cancel₀ _ ((map_ne_zero_iff _ (faithful R)).mpr hb)]

end SharpPeriods.DeligneNormalAlgebra


end

/-! ## Every derivation preserves the conductor of the normalization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalAlgebra
open DeligneNormalization
variable (R:Type) [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]

open SharpPeriods.Lattice (RingDerivative)
variable (D:RingDerivative R)
abbrev I := conductor (first R)
abbrev deriv : RingDerivative (K R) := ⟨D.extended,D.mul⟩
theorem extends_integrally (x:closure R) : IsIntegral R ((deriv R D).op x.val) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  let _ : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  refine DeligneIntegralDerivative.integral (deriv R D) ?_ x.prop
  rintro _ ⟨z,rfl⟩
  exact ⟨D.op z,(D.value_embed z).symm⟩
def extension (x:closure R) : closure R := ⟨_,extends_integrally R D x⟩
theorem base (a:R) : extension R D (first R a)=first R (D.op a) := Subtype.ext (D.value_embed a)
theorem product (x y:closure R) : extension R D (x*y)=extension R D x*y+x*extension R D y :=
  Subtype.ext (D.mul x.val y.val)
theorem stable (a:R) (h:a∈I R) : D.op a∈I R := by
  intro x
  obtain ⟨t,ht⟩ := h x
  have b : extension R D (first R a*x)∈(first R).range := by erw [←ht,base];exact ⟨_,rfl⟩
  rw [product,base] at b
  exact ((first R).range.toSubmodule.add_mem_iff_left (h _)).mp b
theorem normal [Algebra.Smooth ℂ R] {n:ℕ} (E:Coframe.Coordinates ℂ R (Fin n)) :
    IsIntegrallyClosed R := by
  obtain ⟨b,h,e⟩ := nonzero (first R) (normalizes R)
  have q : I R=⊤ := AlgebraicBundleCoherent.simple E _ (fun _ r => ⟨b,h,mul_ne_zero r e⟩)
    (fun j => stable R (E.frame j))
  have : 1∈I R := (Ideal.eq_top_iff_one _).mp q
  apply (isIntegrallyClosed_iff (K R)).mpr
  intro x hx
  let y : closure R := ⟨x,hx⟩
  obtain ⟨z,hz⟩ := this y
  rw [map_one,one_mul] at hz
  exact ⟨z,congrArg Subtype.val hz⟩

end SharpPeriods.DeligneNormalAlgebra


end

/-! ## Descent of normality from differential coordinate charts -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalAlgebra
open DeligneNormalization
variable (R:Type) [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]

variable {J:Type} [Fintype J] (E:Coframe.Coordinates ℂ R J)
def index : Coframe.Coordinates ℂ R (Fin (Fintype.card J)) := by
  let f := (Fintype.equivFin J).symm
  refine {frame:=E.frame ∘ f,x:=E.x ∘ f,base:=fun i => E.base (f i),
          dual:=fun i j => ?_,commute:=fun i j => E.commute (f i) (f j),
          unique:=fun U V a b => E.unique U V a ?_}
  · by_cases h:i=j <;> simp [comp_apply,E.dual,f.injective.eq_iff,h]
  intro j
  obtain ⟨i,rfl⟩ := f.surjective j
  exact b i

def denominator (x:K R) : Ideal R where
  carrier := {a | incl R a*x∈(incl R).range}
  zero_mem' := by simp
  add_mem' h t := by rw [mem_ofPred_eq,map_add,add_mul];exact (incl R).range.add_mem h t
  smul_mem' a b h := by
    rw [mem_ofPred_eq,smul_eq_mul,map_mul,mul_assoc]
    exact (incl R).range.mul_mem ⟨a,rfl⟩ h
omit [Algebra ℂ R] [Algebra.FiniteType ℂ R] in
theorem clears {x:K R} (hx:IsIntegral R x) (a:R) (h:a≠0) [IsIntegrallyClosed (Localization.Away a)] :
    a∈(denominator R x).radical := by
  let S := Localization.Away a
  have : IsDomain S := IsLocalization.Away.isDomain _ h
  have v : IsUnit (incl R a) := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (faithful R)).mpr h)
  let f : S→+*K R := IsLocalization.Away.lift a v
  let _ := f.toAlgebra
  have : IsScalarTower R S (K R) := IsScalarTower.of_algebraMap_eq fun r => (IsLocalization.Away.lift_eq a v r).symm
  have : IsFractionRing S (K R) := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers a) S _
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (hx.tower_top (A:=S))
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj a y
  refine ⟨n,b,?_⟩
  change algebraMap R (K R) b=algebraMap R (K R) (a^n)*x
  rw [IsScalarTower.algebraMap_apply R S (K R),IsScalarTower.algebraMap_apply R S (K R),←hy,←map_mul,mul_comm,map_pow,hb]

theorem smooth [Algebra.Smooth ℂ R] : IsIntegrallyClosed R := by
  obtain ⟨s,hs,c⟩ := SmoothDescent.framed ℂ R
  apply (isIntegrallyClosed_iff (K R)).mpr
  intro x hx
  let I := denominator R x
  have t : Ideal.span (s:Set R)≤I.radical := Ideal.span_le.mpr (by
    intro a ha
    by_cases h:a=0
    · rw [h];exact I.radical.zero_mem
    let S := Localization.Away a
    have : IsDomain S := IsLocalization.Away.isDomain _ h
    obtain ⟨J,t,⟨E⟩⟩ := c a ha a dvd_rfl
    have : Algebra.Etale R S := Algebra.Etale.of_isLocalizationAway a
    have : Algebra.Smooth ℂ S := Algebra.Smooth.comp ℂ R S
    have : IsIntegrallyClosed S := normal S (index S E.frame)
    exact clears R hx a h)
  obtain ⟨n,hn⟩ := t (show 1∈Ideal.span (s:Set R) by rw [hs];trivial)
  rw [one_pow] at hn
  obtain ⟨b,hb⟩ := hn
  rw [map_one,one_mul] at hb
  exact ⟨b,hb⟩
structure Claims : Prop where
  finite : ∀(R:Type) [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R],Normalizes (first R)
  smooth : ∀(R:Type) [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] [Algebra.Smooth ℂ R],
    IsIntegrallyClosed R
theorem verified : Claims := ⟨@normalizes,@smooth⟩

end SharpPeriods.DeligneNormalAlgebra
