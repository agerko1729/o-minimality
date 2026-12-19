module

public import PeriodSmoothBase.Equations
public import Mathlib.RingTheory.Extension.Presentation.Basic
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import PeriodSmoothBase.Local
public import PeriodConnecting.Lifts

@[expose] public section

/-! # Reading algebra presentations in affine coordinates -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.SmoothBase

variable {K : Type} [CommRing K] [Algebra ℂ K] {a n : ℕ}

def presented (P : Algebra.Presentation ℂ K (Fin (n+a)) (Fin a)) : Equations K n where
  a := a
  morphism := MvPolynomial.aeval P.val
  onto s := ⟨P.toGenerators.σ' s,P.toGenerators.aeval_val_σ' s⟩
  equation := P.relation
  spans := by
    have h := P.span_range_relation_eq_ker
    change _ = RingHom.ker (algebraMap P.Ring K) at h
    rw [P.algebraMap_eq] at h
    exact h

theorem of_card {ι σ : Type} [Fintype ι] [Fintype σ] (P : Algebra.Presentation ℂ K ι σ)
    (h : n+Fintype.card σ = Fintype.card ι) : Nonempty (Equations K n) := by
  let e : Fin (n+Fintype.card σ) ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin,h])
  exact ⟨presented (P.reindex e (Fintype.equivFin σ).symm)⟩

end SharpPeriods.Variation.SmoothBase


end

/-! # Differential coordinates on standard smooth algebras -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.SmoothBase

variable (K : Type) [CommRing K] [Algebra ℂ K]

theorem standard_coordinates [Algebra.IsStandardSmooth ℂ K] :
    ∃ (n : ℕ) (t : Fin n → K) (d : Fin n → Derivation ℂ K K), Coordinates t d := by
  obtain ⟨ι,σ,hs,hi,⟨P⟩⟩ := (inferInstance : Algebra.IsStandardSmooth ℂ K).out
  let _ := hs
  let _ := hi
  let T := ↥(range P.map)ᶜ
  let _ := Fintype.ofFinite T
  let e := Fintype.equivFin T
  let b := P.basisKaehler.reindex e
  let t := fun i => P.val (e.symm i).val
  refine ⟨_,t,Coordinates.field b,Coordinates.of_basis _ _ fun i => ?_⟩
  exact (P.basisKaehler.reindex_apply e i).trans (P.basisKaehler_apply _)

variable {K} [Nontrivial K] {n : ℕ} {t : Fin n → K} {d : Fin n → Derivation ℂ K K}

theorem smooth_equations [Algebra.Smooth ℂ K] (h : Coordinates t d) : Nonempty (Equations K n) := by
  have hb : range h.basis ⊆ range (KaehlerDifferential.D ℂ K) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨t i,(h.basis_apply i).symm⟩
  obtain ⟨ι,σ,hs,hi,⟨P⟩⟩ := (Algebra.IsStandardSmooth.of_basis_kaehlerDifferential h.basis hb).out
  let _ := hs
  let _ := hi
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite σ
  have hi := Fintype.card_congr (h.basis.indexEquiv P.basisKaehler)
  rw [Fintype.card_fin,Fintype.card_compl_set,Set.card_range_of_injective P.map_inj] at hi
  have hm := Fintype.card_le_of_injective P.map P.map_inj
  exact of_card P.toPresentation (show n+Fintype.card σ = Fintype.card ι by omega)

end SharpPeriods.Variation.SmoothBase


end

/-! # Local analytic coordinate charts over the smooth locus -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.SmoothBase

variable {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] {n : ℕ}
    (B : Affine K) {t : Fin n → K} {d : Fin n → Derivation ℂ K K}
    (p : K →ₐ[ℂ] ℂ) {U : Set B.Ambient} (hU : U ∈ 𝓝[B.locus ⊥] (B.store p))

include hU in
theorem smooth_chart [Algebra.Smooth ℂ K] (h : Coordinates t d) :
    ∃ C : Chart B (Coordinates.centered t p), C.point 0 = B.store p ∧ C.region ⊆ U ∧
      ∀ y ∈ C.region, C.region ∈ 𝓝[B.locus ⊥] y := by
  obtain ⟨P⟩ := smooth_equations h
  exact P.at_point B (h.center p) p (Coordinates.vanishes p) hU

include hU in
theorem standard_chart [Algebra.IsStandardSmooth ℂ K] :
    ∃ (n : ℕ) (t : Fin n → K) (d : Fin n → Derivation ℂ K K) (C : Chart B t),
      Coordinates t d ∧ C.point 0 = B.store p ∧ C.region ⊆ U ∧
        ∀ y ∈ C.region, C.region ∈ 𝓝[B.locus ⊥] y := by
  obtain ⟨n,t,d,h⟩ := standard_coordinates K
  obtain ⟨C,hC⟩ := smooth_chart B p hU h
  exact ⟨n,_,d,C,h.center p,hC⟩

end SharpPeriods.Variation.SmoothBase


end

/-! # Extending vector fields by étale base change -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Localization

open KaehlerDifferential
open scoped TensorProduct

variable (K L : Type) [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] [Algebra.FormallyEtale K L]

def prolong (τ : Derivation ℂ K K) : Derivation ℂ L L :=
  let g := ((Algebra.linearMap K L).comp τ.liftKaehlerDifferential).liftBaseChange L
  (g.comp (tensorKaehlerEquivOfFormallyEtale ℂ K L).symm.toLinearMap).compDer (D ℂ L)

theorem related (τ : Derivation ℂ K K) : Related (IsScalarTower.toAlgHom ℂ K L) τ (prolong K L τ) := by
  intro a
  change ((Algebra.linearMap K L).comp τ.liftKaehlerDifferential).liftBaseChange L
    ((tensorKaehlerEquivOfFormallyEtale ℂ K L).symm (D ℂ L (algebraMap K L a))) = algebraMap K L (τ a)
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp

end SharpPeriods.Variation.Localization
