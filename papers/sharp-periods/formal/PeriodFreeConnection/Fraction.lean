module

public import PeriodFreeConnection.Fiber

@[expose] public section

/-!
# Generic points of an affine integral scheme are fraction fields
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.FreeConnection

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes

variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
  (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))

variable {L : Type} [Field L] [Algebra ℂ L] (p : FieldPoint (space A) L)

abbrev chartAlg (U : Op (space A)) : Algebra ℂ (Op.ring U) := inferInstance

local instance : Algebra ℂ (Op.ring (full A)) := chartAlg (full A)

theorem fromRing_top : (fromRing (full A)).toRingHom = (Scheme.ΓSpecIso (.of A)).inv.hom := by
  have he : Spec.map (CommRingCat.ofHom (fromRing (full A)).toRingHom) =
      Spec.map (Scheme.ΓSpecIso (.of A)).inv := by
    have e := congrArg Over.Hom.left (Schemes.spec_recover (inclusion (full A)))
    refine e.trans ?_
    exact (IsAffineOpen.fromSpec_top).trans (Scheme.isoSpec_Spec_inv _)
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)

theorem fromRing_bijective : Bijective (fromRing (full A)) := by
  change Bijective (fromRing (full A)).toRingHom
  rw [fromRing_top]
  exact (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv.bijective

theorem fraction [IsDomain A] (hp : p.Generic) :
    Function.Injective (Schemes.algebraMapOf p) ∧
    ∀ z : L, ∃ a b : A, Schemes.algebraMapOf p a = Schemes.algebraMapOf p b * z ∧
      Schemes.algebraMapOf p b ≠ 0 := by
  let U := full A
  have h : p.center ∈ U.val := allCenter p
  let _ := chartAlg U
  let e := RingEquiv.ofBijective (fromRing U).toRingHom fromRing_bijective
  have : NoZeroDivisors (Op.ring U) := e.symm.injective.noZeroDivisors _ (map_zero _) (map_mul _)
  let I := (U.property.primeIdealOf ⟨p.center,h⟩).asIdeal
  have : I.IsPrime := (U.property.primeIdealOf ⟨p.center,h⟩).isPrime
  let _ := (space A).left.presheaf.algebra_section_stalk (⟨p.center,h⟩ : U.val)
  have : IsLocalization.AtPrime p.ring I := U.property.isLocalization_stalk ⟨p.center,h⟩
  rw [← baseField p U h]
  have hi : Function.Injective (p.onRing U h) :=
    hp.1.comp (IsLocalization.injective p.ring I.primeCompl_le_nonZeroDivisors)
  refine ⟨hi.comp fromRing_bijective.1,fun z => ?_⟩
  obtain ⟨t,rfl⟩ := hp.2 z
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj I.primeCompl t
  obtain ⟨x,hx⟩ := fromRing_bijective.2 a
  obtain ⟨y,hy⟩ := fromRing_bijective.2 b.val
  refine ⟨x,y,?_,?_⟩
  · rw [AlgHom.comp_apply,AlgHom.comp_apply,hx,hy]
    change p.char (algebraMap (Op.ring U) _ a) = p.char (algebraMap (Op.ring U) _ b.val) * p.char t
    rw [← map_mul,mul_comm,he]
  · rw [AlgHom.comp_apply,hy]
    exact ((IsLocalization.map_units p.ring b).map p.char).ne_zero

end SharpPeriods.FreeConnection
