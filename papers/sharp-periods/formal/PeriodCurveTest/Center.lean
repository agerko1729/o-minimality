module

public import PeriodCurveTest.Model
public import Mathlib.RingTheory.FiniteType

@[expose] public section

/-!
# Evaluation at the center and a finite affine presentation for the trait
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open IsLocalRing MvPolynomial

variable {k R : Type} [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
  [IsDomain R] [IsDiscreteValuationRing R] (C : Model k R)

namespace Model

include C in
theorem center : ∃ ρ : R →ₐ[k] k, ∀ x, ρ x = 0 ↔ x ∈ maximalIdeal R := by
  let e := (residue R).comp (algebraMap k R)
  have he : Function.Surjective e := by
    intro x
    obtain ⟨y,rfl⟩ := residue_surjective x
    obtain ⟨c,hc⟩ := C.closed y
    rw [← residue_eq_zero_iff,map_sub,sub_eq_zero] at hc
    exact ⟨c,hc.symm⟩
  let f := RingEquiv.ofBijective e ⟨e.injective,he⟩
  let ρ : R →ₐ[k] k := { f.symm.toRingHom.comp (residue R) with
    commutes' := fun c => f.symm_apply_apply c }
  refine ⟨ρ,fun x => ?_⟩
  change f.symm (residue R x) = 0 ↔ _
  rw [map_eq_zero,residue_eq_zero_iff]

variable {I : Type} (π : MvPolynomial I k →ₐ[k] C.B) (hπ : Function.Surjective π)

def evaluate := (IsScalarTower.toAlgHom k C.B R).comp π

include hπ in
omit [IsAlgClosed k] [IsDomain R] [IsDiscreteValuationRing R] in
theorem quotient (x : R) : ∃ a b, IsUnit (C.evaluate π b) ∧ x * C.evaluate π b = C.evaluate π a := by
  obtain ⟨⟨y,z⟩,he⟩ := IsLocalization.surj C.p.asIdeal.primeCompl x
  obtain ⟨a,ha⟩ := hπ y
  obtain ⟨b,hb⟩ := hπ z
  refine ⟨a,b,?_⟩
  change IsUnit (algebraMap _ _ (π b)) ∧ x * algebraMap _ _ (π b) = algebraMap _ _ (π a)
  rw [ha,hb]
  exact ⟨IsLocalization.map_units R z,he⟩

include hπ in
omit [IsAlgClosed k] [IsDomain R] [IsDiscreteValuationRing R] in
theorem factor {S : Type} [CommRing S] [Algebra k S] (φ : MvPolynomial I k →ₐ[k] S)
    (h : ∀ p, C.evaluate π p = 0 → φ p = 0) (hu : ∀ p, IsUnit (C.evaluate π p) → IsUnit (φ p)) :
    ∃ f : R →ₐ[k] S, ∀ p, f (C.evaluate π p) = φ p := by
  have he : RingHom.ker π.toRingHom ≤ RingHom.ker φ.toRingHom := by
    intro p hp
    exact h p (by change algebraMap C.B R (π p) = 0; rw [show π p = 0 from hp,map_zero])
  let g := π.liftOfSurjective hπ φ he
  have hg (p) : g (π p) = φ p := AlgHom.liftOfSurjective_apply ..
  have hz (z : C.p.asIdeal.primeCompl) : IsUnit (g.toRingHom z) := by
    obtain ⟨b,hb⟩ := hπ z
    change IsUnit (g (z:C.B))
    rw [← hb,hg]
    apply hu
    change IsUnit (algebraMap C.B R (π b))
    rw [hb]
    exact IsLocalization.map_units R z
  let v : R →+* S := IsLocalization.lift hz
  have hv (b) : v (algebraMap C.B R b) = g b := IsLocalization.lift_eq hz b
  let f : R →ₐ[k] S := { v with
    commutes' := fun c => by
      change v (algebraMap k R c) = _
      rw [IsScalarTower.algebraMap_apply k C.B R,hv,g.commutes] }
  exact ⟨f,fun p => (hv (π p)).trans (hg p)⟩

end Model

end SharpPeriods.CurveTest
