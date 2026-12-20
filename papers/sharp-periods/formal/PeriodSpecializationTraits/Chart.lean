module

public import Mathlib.RingTheory.RingHom.Etale
public import PeriodSpecializationTraits.Etale

@[expose] public section

/-!
# Realizing a one-variable discrete valuation ring on an étale algebraic curve
-/

namespace SharpPeriods.SpecializationTraits

open CurveTest

set_option autoImplicit false

noncomputable section

/-!
## A centered affine curve chart with an étale parameter
-/

section Chart

variable {k C R : Type} [Field k] [CommRing C] [Algebra k C] [CommRing R] [Algebra k R]

/-- A principal neighborhood of a smooth curve point. The fraction
condition identifies the actual algebraic local ring at the center. -/
structure Chart (k R : Type) [Field k] [CommRing R] [Algebra k R] (t : R) where
  A : Type
  [comm : CommRing A]
  [alg : Algebra k A]
  map : A →ₐ[k] R
  injective : Function.Injective map
  coordinate : A
  parameter : map coordinate = t
  etale : (Polynomial.aeval coordinate : P k →ₐ[k] A).toRingHom.Etale
  localizes : ∀ z : R, ∃ a b, IsUnit (map b) ∧ z * map b = map a

attribute [instance] Chart.comm Chart.alg

namespace Chart

variable {t : R} (A : Chart k R t)

instance [IsDomain R] : IsDomain A.A := A.injective.isDomain A.map.toRingHom

theorem at_prime [IsLocalRing R] :
    letI := A.map.toRingHom.toAlgebra
    IsLocalization.AtPrime R (center A.A R) := by
  let : Algebra A.A R := A.map.toRingHom.toAlgebra
  refine (isLocalization_iff (center A.A R).primeCompl R).mpr
    ⟨fun a => (outside A.A R a).mp a.prop,?_,fun h => ⟨1,by rw [A.injective h]⟩⟩
  intro z
  obtain ⟨a,b,hb,hz⟩ := A.localizes z
  exact ⟨⟨a,⟨b,(outside A.A R b).mpr hb⟩⟩,hz⟩

end Chart

def extend (f : C →ₐ[k] R) (x : C) (hx : IsUnit (f x)) : Localization.Away x →ₐ[k] R :=
  IsLocalization.Away.liftAlgHom x hx

theorem extend_map (f : C →ₐ[k] R) (x : C) (hx : IsUnit (f x)) (a : C) :
    extend f x hx (algebraMap C (Localization.Away x) a) = f a :=
  IsLocalization.Away.lift_eq x hx a

theorem extend_injective (f : C →ₐ[k] R) (hf : Function.Injective f)
    (x : C) (hx : IsUnit (f x)) : Function.Injective (extend f x hx) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (Submonoid.powers x) z
  have ha := congrArg (extend f x hx) he
  rw [map_mul,hz,zero_mul,extend_map,← map_zero f] at ha
  rw [← hf ha,map_zero] at he
  exact (IsLocalization.map_units (Localization.Away x) b).mul_left_eq_zero.mp he

theorem extend_localizes (f : C →ₐ[k] R) (hf : ∀ z : R, ∃ a b, IsUnit (f b) ∧ z * f b = f a)
    (x : C) (hx : IsUnit (f x)) (z : R) :
    ∃ a b, IsUnit (extend f x hx b) ∧ z * extend f x hx b = extend f x hx a := by
  obtain ⟨a,b,hb,he⟩ := hf z
  refine ⟨algebraMap C _ a,algebraMap C _ b,?_⟩
  simp only [extend_map]
  exact ⟨hb,he⟩

end Chart

/-!
## Realizing a one-variable discrete valuation ring on an étale algebraic curve
-/

section Existence

variable {k R L : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing R]
  [IsDomain R] [IsDiscreteValuationRing R] [Field L] [Algebra k R] [Algebra k L]
  [Algebra R L] [IsScalarTower k R L] [IsFractionRing R L]

theorem chart (T : Trait k R L) : Nonempty (Chart k R T.t) := by
  let : Algebra (P k) R := atParameter k T.t
  let : Algebra (P k) L := ((algebraMap R L).comp (algebraMap (P k) R)).toAlgebra
  have : IsScalarTower (P k) R L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (P k) R :=
    .of_algebraMap_eq fun c => ((Polynomial.aeval T.t : P k →ₐ[k] R).commutes c).symm
  let C := integralClosure (P k) R
  obtain ⟨hd,hf,hr⟩ := curve_normal T
  have : IsDedekindDomain C := hd
  have : Module.Finite (P k) C := hf
  have : IsFractionRing C L := hr
  let v : C := algebraMap (P k) C Polynomial.X
  have hv : algebraMap C R v = T.t := Polynomial.aeval_X _
  have ht : Irreducible (algebraMap (P k) R Polynomial.X) := by
    change Irreducible (Polynomial.aeval T.t Polynomial.X)
    rw [Polynomial.aeval_X]
    exact T.prime
  have : IsLocalization.AtPrime R (center C R) := local_ring C R L (center_ne (hv.symm ▸ T.prime))
  have hj : Function.Injective (algebraMap (P k) C) := by
    have hh := (transcendental_iff_injective.mp (transcendental T))
    intro x y he
    apply hh
    change Polynomial.aeval ((IsScalarTower.toAlgHom k R L) T.t) x =
      Polynomial.aeval ((IsScalarTower.toAlgHom k R L) T.t) y
    rw [Polynomial.aeval_algHom_apply,Polynomial.aeval_algHom_apply]
    exact congrArg (algebraMap R L) (congrArg (algebraMap C R) he)
  obtain ⟨a,ha,he⟩ := etale (P k) ht hj k
  let g := IsScalarTower.toAlgHom k C R
  let B := Localization.Away a
  let w := algebraMap C B v
  have hp : (Polynomial.aeval w : P k →ₐ[k] B).toRingHom = algebraMap (P k) B := by
    have eq : Polynomial.aeval w = IsScalarTower.toAlgHom k (P k) B := by
      apply Polynomial.algHom_ext
      exact (Polynomial.aeval_X _).trans (IsScalarTower.algebraMap_apply (P k) C B _).symm
    exact congrArg AlgHom.toRingHom eq
  refine ⟨{ A := B, map := extend g a ha, injective := extend_injective g Subtype.val_injective a ha,
            coordinate := w, parameter := (extend_map g a ha v).trans hv,
            etale := hp.symm ▸ RingHom.etale_algebraMap.mpr he,
            localizes := extend_localizes g ?_ a ha }⟩
  intro z
  obtain ⟨⟨c,d⟩,hh⟩ := IsLocalization.surj (center C R).primeCompl z
  exact ⟨c,d,(outside C R d).mp d.prop,hh⟩

end Existence

end
end SharpPeriods.SpecializationTraits
