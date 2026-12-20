module

public import PeriodCurveTest.Uniformizer
public import PeriodCurveTest.Fields
public import PeriodCurveTest.ConstantsAt
public import PeriodCurveTest.Conjugates

@[expose] public section

/-!
# Simultaneous realization on a complex curve at a place above a transverse divisor
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

variable {k R H G F : Type} [Field k] [CommRing R] [Field H] [Algebra k H] [Algebra R H]
  [Field G] [Field F] [Algebra G F]

/-- The original field and all required conjugates in a complex
curve field. The complex scalar action is allowed to change outside
the finite field of definition of the input equations. -/
structure Lifts (T : Trait k R H) (b : G →+* H) (c : ℂ →+* k) (p : Finset ℂ) (F : Type) [Field F] [Algebra G F] where
  S : Type
  L : Type
  [ring : CommRing S]
  [domain : IsDomain S]
  [dvr : IsDiscreteValuationRing S]
  [field : Field L]
  [base : Algebra G L]
  [localMap : Algebra R S]
  [fieldMap : Algebra R L]
  [embed : Algebra S L]
  [tower : IsScalarTower R S L]
  [fraction : IsFractionRing S L]
  [scalar : Algebra ℂ S]
  [complex : Algebra ℂ L]
  [scalarTower : IsScalarTower ℂ S L]
  g : H →ₐ[R] L
  extends_base : ∀ x, algebraMap G L x = g (b x)
  fixed : ∀ x ∈ p, g (algebraMap k H (c x)) = algebraMap ℂ L x
  contains : ∀ x : k, ∃ z : ℂ, g (algebraMap k H x) = algebraMap ℂ L z
  curve : Trait ℂ S L
  change : curve.Parameter (algebraMap R S T.t)
  J : Type
  [finite : Fintype J]
  f : J → F →ₐ[G] L
  injective : Function.Injective f
  degree : Fintype.card J = Module.finrank G F

attribute [instance] Lifts.ring Lifts.domain Lifts.dvr Lifts.field Lifts.base Lifts.localMap Lifts.fieldMap
  Lifts.embed Lifts.tower Lifts.fraction Lifts.scalar Lifts.complex Lifts.scalarTower Lifts.finite

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R H]
  [Module.Finite G F] [Algebra.IsSeparable G F] (T : Trait k R H)
  (b : G →+* H) (c : ℂ →+* k) (p : Finset ℂ)

theorem lifts (q : ℚ →+* R) (hk : Cardinal.mk k ≤ Cardinal.mk ℂ) : Nonempty (Lifts T b c p F) := by
  let Ω := AlgebraicClosure H
  let a := algebraMap H Ω
  let r := a.comp (algebraMap R H)
  let : Algebra k Ω := (a.comp (algebraMap k H)).toAlgebra
  let : Algebra G Ω := (a.comp b).toAlgebra
  obtain ⟨V,hV,hlocal⟩ := IsLocalRing.exists_factor_valuationRing r
  have hc (z : k) : algebraMap k Ω z ∈ V := by
    obtain ⟨x,hx⟩ := constant_integer T q z
    change a (algebraMap k H z) ∈ V
    rw [← hx];exact hV x
  obtain ⟨e,he,heV,hec,_⟩ := complex_constants V hc c hk p
  let : Algebra ℂ Ω := e.toAlgebra
  let J := F →ₐ[G] Ω
  obtain ⟨L,hL,hH,hF⟩ := finite_curve (c := ℂ) (algebraMap R H T.t) T.finite hec b
    (fun j : J => j.toRingHom) (fun j => j.commutes)
  have := hL
  let g := a.codRestrict L.toSubfield hH
  let m := g.comp (algebraMap R H)
  let w := algebraMap (↥L) Ω
  let S := V.comap w
  have hr (x : R) : m x ∈ S := hV x
  have hz (z : ℂ) : algebraMap ℂ L z ∈ S := heV z
  let : Algebra G L := (g.comp b).toAlgebra
  let : Algebra R L := m.toAlgebra
  let : Algebra R S := (m.codRestrict S.toSubring hr).toAlgebra
  let : Algebra ℂ S := ((algebraMap ℂ L).codRestrict S.toSubring hz).toAlgebra
  let : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower ℂ S L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let y := algebraMap R S T.t
  have hn : y ≠ 0 := fun h => T.prime.ne_zero (IsFractionRing.injective R H (g.injective (by
    change algebraMap S L y = g (algebraMap R H 0)
    rw [h,map_zero,map_zero,map_zero])))
  have hu : ¬IsUnit y := by
    let v := (w.comp (algebraMap S L)).codRestrict V.toSubring (fun x => x.property)
    exact fun h => T.prime.not_isUnit (hlocal.1 _ (h.map v))
  have hy := finite_inside _ L (algebraMap S L y) rfl
  let C := (normalize hn hu hy).some
  let : IsDiscreteValuationRing S := C.dvr
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible S
  obtain ⟨U,_⟩ := C.trait (L := ↥L) ht
  let f (j : J) : F →ₐ[G] L :=
    { j.toRingHom.codRestrict L.toSubfield (hF j) with commutes' := fun x => Subtype.ext (j.commutes x) }
  refine ⟨{ S := S, L := L, g := { g with commutes' := fun _ => rfl }, extends_base := fun _ => rfl,
            fixed := ?_, contains := ?_, curve := U, change := (U.parameter_exists hn hu).some,
            J := J, f := f, injective := ?_, degree := AlgHom.card G F Ω }⟩
  · exact fun x hx => Subtype.ext (he x hx).symm
  · intro x
    obtain ⟨z,hz⟩ := hec x
    exact ⟨z,Subtype.ext hz.symm⟩
  · intro i j h
    exact AlgHom.ext fun x => congrArg Subtype.val (DFunLike.congr_fun h x)

end SharpPeriods.CurveTest
