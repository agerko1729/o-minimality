module

public import PeriodCurveTest.Trait
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-!
# Closed points on affine normal curves
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open IsLocalRing IsDedekindDomain

variable (k R : Type) [Field k] [CommRing R] [Algebra k R]

/-- An affine normal curve and a closed point at which the
localized ring is the specified ring. -/
structure Model where
  B : Type
  [ring : CommRing B]
  [normal : IsDedekindDomain B]
  [scalar : Algebra k B]
  [finite : Algebra.FiniteType k B]
  p : HeightOneSpectrum B
  [toLocal : Algebra B R]
  [tower : IsScalarTower k B R]
  [localized : IsLocalization.AtPrime R p.asIdeal]

attribute [instance] Model.ring Model.normal Model.scalar Model.finite Model.toLocal Model.tower Model.localized

variable {k R}

namespace Model

variable (C : Model k R)

include C

theorem dvr [IsDomain R] : IsDiscreteValuationRing R :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ C.p.ne_bot R

theorem essential : Algebra.EssFiniteType k R := by
  let : Algebra.EssFiniteType C.B R := .of_isLocalization R C.p.asIdeal.primeCompl
  exact Algebra.EssFiniteType.comp k C.B R

theorem closed [IsAlgClosed k] [IsDomain R] [IsLocalRing R] (x : R) :
    ∃ c : k, x - algebraMap k R c ∈ maximalIdeal R := by
  let I := C.p.asIdeal
  let : Field (C.B ⧸ I) := Ideal.Quotient.field I
  have : Module.Finite k (C.B ⧸ I) := finite_of_finite_type_of_isJacobsonRing k _
  let f := (residue R).comp (algebraMap C.B R)
  let g := (residue R).comp (algebraMap k R)
  have hs (y : C.B) : ∃ c : k, f y = g c := by
    obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2 (Ideal.Quotient.mk I y)
    have he : y - algebraMap k C.B c ∈ I := Ideal.Quotient.eq.mp hc.symm
    have hz : algebraMap C.B R (y - algebraMap k C.B c) ∈ maximalIdeal R :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ I _).mpr he
    rw [map_sub,← IsScalarTower.algebraMap_apply k C.B R,← residue_eq_zero_iff,map_sub,sub_eq_zero] at hz
    exact ⟨c,hz⟩
  obtain ⟨⟨y,z⟩,he⟩ := IsLocalization.surj I.primeCompl x
  obtain ⟨a,ha⟩ := hs y
  obtain ⟨b,hb⟩ := hs z
  have hu : f z ≠ 0 := ((IsLocalization.map_units R z).map (residue R)).ne_zero
  refine ⟨a/b,?_⟩
  rw [← residue_eq_zero_iff,map_sub,sub_eq_zero]
  change residue R x = g (a/b)
  rw [map_div₀,← ha,← hb,eq_div_iff hu]
  exact (map_mul (residue R) _ _).symm.trans (congrArg (residue R) he)

theorem digit [IsAlgClosed k] [IsDomain R] [IsDiscreteValuationRing R] {t : R} (h : Irreducible t) (x : R) :
    ∃ (c : k) (y : R), x = algebraMap k R c + t*y := by
  obtain ⟨c,hc⟩ := C.closed x
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp h,Ideal.mem_span_singleton] at hc
  obtain ⟨y,hy⟩ := hc
  exact ⟨c,y,sub_eq_iff_eq_add'.mp hy⟩

end Model

section Local

variable {B L : Type} [CommRing B] [Algebra k B] [IsDedekindDomain B] [Algebra.FiniteType k B]
  [Field L] [Algebra R L] [Algebra B L] [IsFractionRing R L] [IsFractionRing B L]
  [Algebra B R] [IsLocalRing R] [IsScalarTower k B R] [IsScalarTower B R L]

include L in
theorem local_model (b : B) (hb : b ≠ 0) (hu : ¬ IsUnit (algebraMap B R b)) : Nonempty (Model k R) := by
  let p := (maximalIdeal R).comap (algebraMap B R)
  have hp : p ≠ ⊥ := fun h => hb (show b ∈ (⊥ : Ideal B) from
    h ▸ (show b ∈ p from (mem_maximalIdeal _).mpr hu))
  let v : HeightOneSpectrum B := ⟨p,inferInstance,hp⟩
  have unit (x : B) : x ∈ p.primeCompl ↔ IsUnit (algebraMap B R x) := notMem_maximalIdeal
  have eqn (x : R) (a c : B) :
      algebraMap R L x * algebraMap B L a = algebraMap B L c → x * algebraMap B R a = algebraMap B R c := by
    intro e
    apply IsFractionRing.injective R L
    rwa [map_mul,← IsScalarTower.algebraMap_apply B R L,← IsScalarTower.algebraMap_apply B R L]
  let : IsLocalization.AtPrime R p := by
    refine ⟨⟨fun x => (unit _).mp x.property,fun x => ?_,fun {x y} e => ?_⟩⟩
    · obtain ⟨n,d,e|e⟩ := v.exists_primeCompl_mul_eq_or_mul_eq (algebraMap R L x)
      · exact ⟨⟨n,d⟩,eqn _ _ _ e⟩
      · have h := eqn _ _ _ e
        have hn : n ∈ p.primeCompl := (unit n).mpr (isUnit_of_mul_isUnit_right (h.symm ▸ (unit _).mp d.property))
        exact ⟨⟨d,⟨n,hn⟩⟩,h⟩
    · have w : x = y := IsFractionRing.injective B L (by
        rw [IsScalarTower.algebraMap_apply B R L,IsScalarTower.algebraMap_apply B R L,e])
      exact ⟨1,by rw [w]⟩
  exact ⟨{ B := B, p := v }⟩

end Local

end SharpPeriods.CurveTest
