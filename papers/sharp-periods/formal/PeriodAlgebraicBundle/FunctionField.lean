module

public import PeriodAlgebraicBundle.FieldPoint
public import PeriodSpecializationModules.Model
public import Mathlib.RingTheory.Unramified.LocalRing

@[expose] public section

/-! # Generic points and their exact function fields -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.FieldPoint

open AlgebraicGeometry IsLocalRing
open scoped AlgebraicGeometry

variable {X : Schemes.Space} {L : Type} [Field L] [Algebra ℂ L] (p : FieldPoint X L)

/-- A field-valued point presenting the entire function field.
Its structure homomorphism identifies the scheme stalk with the field. -/
def Generic : Prop := Bijective p.char

instance : IsLocalHom p.char := Scheme.isLocalHom_stalkClosedPointTo p.left

theorem Generic.field (h : p.Generic) : IsField p.ring :=
  (RingEquiv.ofBijective p.char h).toMulEquiv.isField (Field.toIsField L)

theorem Generic.center (h : p.Generic) {y : X.left} (hy : y ⤳ p.center) : y = p.center := by
  let _ := h.field.toField
  have hh : y ∈ range (X.left.fromSpecStalk p.center) := by rw [Scheme.range_fromSpecStalk]; exact hy
  obtain ⟨a,ha⟩ := hh
  have hh : (a : PrimeSpectrum p.ring) = closedPoint p.ring := @Subsingleton.elim (PrimeSpectrum p.ring) _ _ _
  exact ha.symm.trans ((congrArg (X.left.fromSpecStalk p.center) hh).trans Scheme.fromSpecStalk_closedPoint)

variable (U : Op X) (hx : p.center ∈ U.val)

theorem stalk_prime : (U.property.primeIdealOf ⟨p.center,hx⟩).asIdeal = RingHom.ker (p.onRing U hx) := by
  have hu : IsAffineOpen U.val := U.property
  change (hu.primeIdealOf _).asIdeal = _
  rw [IsAffineOpen.primeIdealOf_eq_map_closedPoint]
  ext a
  change Stalk.scalar p.center hx a ∈ maximalIdeal p.ring ↔ p.char (Stalk.scalar p.center hx a) = 0
  rw [mem_maximalIdeal]
  change ¬ IsUnit _ ↔ _
  exact ⟨fun h => not_ne_iff.mp (fun ht => h (IsUnit.of_map p.char _ (isUnit_iff_ne_zero.mpr ht))),
    fun he hh => (hh.map p.char).ne_zero he⟩

theorem surjective (h : ∀ z : L, ∃ a b : Op.ring U, p.onRing U hx a = p.onRing U hx b * z ∧ p.onRing U hx b ≠ 0) :
    Surjective p.char := by
  intro z
  obtain ⟨a,b,he,hb⟩ := h z
  let g := Stalk.scalar p.center hx
  obtain ⟨t,ht⟩ := (IsUnit.of_map p.char (g b) (isUnit_iff_ne_zero.mpr hb)).exists_right_inv
  refine ⟨t * g a,?_⟩
  change p.char (g a) = p.char (g b) * z at he
  rw [map_mul,he,← mul_assoc,mul_comm (p.char t),← map_mul,ht,map_one,one_mul]

variable {A : Type} [CommRing A] [IsDomain A]

/-- The local ring at an unramified point over the generic point of
an integral base is a field. -/
theorem injective_of_etale (g : A →+* Op.ring U) (hg : g.Etale)
    (hi : Injective ((p.onRing U hx).toRingHom.comp g)) : Injective p.char := by
  let I := (U.property.primeIdealOf ⟨p.center,hx⟩).asIdeal
  let _ : Algebra A (Op.ring U) := g.toAlgebra
  let _ : Algebra.Etale A (Op.ring U) := RingHom.etale_algebraMap.mp hg
  have _ : I.IsPrime := (U.property.primeIdealOf ⟨p.center,hx⟩).isPrime
  have _ : I.LiesOver (⊥ : Ideal A) := ⟨by
    change ⊥ = I.comap g
    rw [show I = _ from p.stalk_prime U hx]
    exact ((RingHom.injective_iff_ker_eq_bot _).mp hi).symm⟩
  let _ := Localization.AtPrime.algebraOfLiesOver (⊥ : Ideal A) I
  have ha : IsField (Localization.AtPrime I) := by
    rw [isField_iff_maximalIdeal_eq,← ((Algebra.isUnramifiedAt_iff_map_eq A ⊥ I).mp inferInstance).2]
    exact Ideal.map_bot
  let _ := X.left.presheaf.algebra_section_stalk (⟨p.center,hx⟩ : U.val)
  have _ : IsLocalization.AtPrime p.ring I := U.property.isLocalization_stalk ⟨p.center,hx⟩
  let e := IsLocalization.algEquiv I.primeCompl p.ring (Localization.AtPrime I)
  let _ := (e.toMulEquiv.isField ha).toField
  exact p.char.injective

end SharpPeriods.AlgebraicBundle.FieldPoint


end

/-! ## The implicit-sheet field is the function field of a component -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Chart

open AlgebraicGeometry MvPolynomial
open scoped AlgebraicGeometry

variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M) (s : C.Pieces)

abbrev FunctionField := (C.generic s).K

def origin := FieldPoint.ofMap C.U (C.into s)
theorem center : (C.origin s).center ∈ C.U.val := FieldPoint.from_mem _ _
theorem exact_map : (C.origin s).onRing C.U (C.center s) = C.into s := FieldPoint.on_from _ _

theorem onto (z : C.FunctionField s) : ∃ a b : C.ring, C.into s a = C.into s b * z ∧ C.into s b ≠ 0 := by
  have e (w) : C.into s (C.Q.morphism w) = (C.generic s).pol w := by
    rw [Chart.into,AlgebraicBundle.into,AlgHom.liftOfSurjective_apply]
    rfl
  obtain ⟨f,hf,hd⟩ := (C.generic s).fractions z
  refine ⟨C.Q.morphism f.num,C.Q.morphism f.den,?_⟩
  rw [e,e]
  exact ⟨hf,hd⟩

def params := (MvPolynomial.aeval C.t : MvPolynomial (Fin C.n) ℂ →ₐ[ℂ] C.ring)

theorem independent : Injective ((C.into s).toRingHom.comp C.params.toRingHom) := by
  let T := C.generic s
  have he : (C.into s).toRingHom.comp C.params.toRingHom = T.ground := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Chart.params,aeval_C,AlgHom.commutes]
      simp only [Point.Component.ground,RingHom.comp_apply,Point.params]
      simp
      rfl
    intro j
    change C.into s (C.params (MvPolynomial.X j)) = T.pol (Point.params _ (MvPolynomial.X j))
    rw [params,aeval_X,Chart.into,into_axes C.Q rfl (C.generic s)]
    exact T.lift_poly (MvPolynomial.X j)
  rw [he]
  exact T.injective

theorem generic_of_etale (h : C.params.toRingHom.Etale) : (C.origin s).Generic := by
  constructor
  · refine (C.origin s).injective_of_etale _ (C.center s) _ h ?_
    rw [exact_map]
    exact C.independent s
  refine (C.origin s).surjective _ (C.center s) ?_
  rw [exact_map]
  exact C.onto s

theorem etale : C.params.toRingHom.Etale := SpecializationModules.etale C.coordinates

theorem function_field : (C.origin s).Generic := C.generic_of_etale s C.etale

end SharpPeriods.AlgebraicBundle.Chart
