module

public import PeriodIntegralModels.Theorem
public import PeriodIntegralTraits.Presentation
public import PeriodKatz.NilRegular

@[expose] public section

/-!
# A full rational logarithmic lattice at the place
-/

namespace SharpPeriods.IntegralTraits

open Set Function Filter Arithmetic CurveTest

set_option autoImplicit false

noncomputable section

/-!
## Rational scalar Fuchs relations on algebraic traits
-/

section uScalar

open RowEquation SharpPeriods.Lattice
variable {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
  [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
  (T : Trait ℂ R L) {r : ℕ} (B : Matrix (Fin r) (Fin r) L)

def eqn := RowEquation.mk T.diff B

theorem fuchs (hs : (eqn T B).Spreads (place R L) (algebraMap R L T.t)) (b : Fin r) :
    ∃ q : List ℚ, q.length ≤ r ∧
      (T.euler B).run q (Pi.single b 1) ∈ lower ((T.euler B).cyclic q (Pi.single b 1)) T.t := by
  let Y := eqn T B
  let F := special T
  let E := T.euler B
  obtain ⟨U⟩ := Y.cyclic b
  have hv : U.Z.Spreads F.R F.t := U.spreads hs
  have h := F.regular (manyPrimes ℂ) U.coeff hv
  let v : Fin (U.d+1) → F.R := fun j => ⟨U.coeff j,h j⟩
  let M := companionMatrix v
  have he : M.map F.R.subtype = U.Z.A := by rw [show M = _ from rfl,companion_map]; rfl
  let f : R ≃+* F.R := toPlace R L
  let u := f.toRingHom.comp E.constants
  obtain ⟨q,hq,ha⟩ := SpecialFiber.rational_packet (Y := U.Z) F (rationalPrimes _) hv u M he
  let J := M.map f.symm
  have hu : J.map (algebraMap R L) = U.Z.A := by
    rw [← he]
    funext j k
    exact congrArg Subtype.val (f.apply_symm_apply (M j k))
  have hj (k) : E.op (U.u k) = mix J U.u k := by
    have ht := U.action (Pi.single k 1)
    rw [standard,U.embed_basis] at ht
    change Y.op (U.u k) = _
    rw [← ht,← hu]
    change (∑ j, (algebraMap R L (J k j)) • U.u j) = _
    simp only [IsScalarTower.algebraMap_smul,mix]
  have hq' (j k) : E.t ∣ packet E.constants J q j k := by
    have hh := map_dvd f.symm (ha j k)
    have h₁ : f.symm F.t = E.t := f.symm_apply_apply _
    have h₂ : f.symm.toRingHom.comp u = E.constants := RingHom.ext fun _ => f.symm_apply_apply _
    change f.symm F.t ∣ (packet u M q).map f.symm.toRingHom j k at hh
    rw [h₁,packet_map,h₂] at hh
    exact hh
  refine ⟨q,?_,(T.compatible B).scalar_relation hq U.first U.shifts hj hq'⟩
  rw [hq]
  simpa using U.free.fintype_card_le_finrank

end uScalar

/-!
## A full rational logarithmic lattice at the place
-/

section uRegular

open SharpPeriods.Lattice
variable {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
  [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
  (T : Trait ℂ R L) {r : ℕ} (B : Matrix (Fin r) (Fin r) L)

theorem regular (h : (eqn T B).Spreads (place R L) (algebraMap R L T.t)) :
    Nearby.Regular (T.euler B) := by
  let v := Pi.basisFun L (Fin r)
  have he (b : Fin r) : (T.euler B).Fuchs (v b) := by
    obtain ⟨q,_,hq⟩ := fuchs T B h b
    rw [show v b = _ from Pi.basisFun_apply _ _ _]
    exact ⟨q,hq⟩
  obtain ⟨N,q,hN,hv,ht⟩ := (T.compatible B).fuchs_lattice Finset.univ v (fun b _ => he b)
  refine ⟨N,q,hN,Nearby.full_of_span _ T.prime ?_,ht⟩
  apply top_unique
  rw [← v.span_eq]
  exact Submodule.span_mono (range_subset_iff.mpr (fun i => hv i (Finset.mem_univ _)))

end uRegular

end
end SharpPeriods.IntegralTraits
