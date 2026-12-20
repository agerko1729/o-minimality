module

public import PeriodAlgebraicBundleFree
import Mathlib.RingTheory.LocalRing.Module

@[expose] public section

/-!
# Lifting exactness from the residue field of a local ring
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open IsLocalRing TensorProduct
open scoped Pointwise TensorProduct
variable (R V : Type) [CommRing R] [IsLocalRing R] [AddCommGroup V] [Module R V]

abbrev radical := maximalIdeal R • (⊤ : Submodule R V)

variable {R V} {W : Type} [AddCommGroup W] [Module R W] (u : V →ₗ[R] W)

theorem sends {x : V} (h : x ∈ radical R V) : u x ∈ radical R W := by
  have he : u x ∈ (radical R V).map u := ⟨x,h,rfl⟩
  rw [radical,Submodule.map_smul''] at he
  exact (show maximalIdeal R • (⊤ : Submodule R V).map u ≤ radical R W from smul_mono_right _ le_top) he

variable [Module.Finite R V] [Module.Finite R W] [Module.Free R W]

theorem split (h : ∀ v, u v ∈ radical R W → v ∈ radical R V) :
    ∃ t : W →ₗ[R] V, t.comp u = LinearMap.id := by
  apply (split_injective_iff_lTensor_residueField_injective u).mpr
  let I := maximalIdeal R
  let e := quotTensorEquivQuotSMul V I
  let b := quotTensorEquivQuotSMul W I
  change Injective (u.lTensor (R ⧸ I))
  rw [← LinearMap.ker_eq_bot]
  apply bot_unique
  intro x hx
  obtain ⟨v,hv⟩ := (radical R V).mkQ_surjective (e x)
  have ex : x = 1 ⊗ₜ[R] v := by
    rw [← quotTensorEquivQuotSMul_symm_mk I v]
    exact e.eq_symm_apply.mpr hv.symm
  have hy : 1 ⊗ₜ[R] u v = (0 : (R ⧸ I) ⊗[R] W) := by
    simpa only [LinearMap.mem_ker,ex,LinearMap.lTensor_tmul] using hx
  have he : u v ∈ radical R W := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply b.symm.injective
    simpa only [b,quotTensorEquivQuotSMul_symm_mk,map_zero] using hy
  change x = 0
  exact e.injective (hv.symm.trans (((Submodule.Quotient.mk_eq_zero _).mpr (h v he)).trans (map_zero e).symm))

/-- The proposed image may be an arbitrary submodule. The quotient
injects as a direct summand into the testing module. -/
theorem lift_exact (P : Submodule R V) (hp : P ≤ u.ker)
    (h : ∀ v, u v ∈ radical R W → ∃ w ∈ P, v-w ∈ radical R V) :
    P = u.ker ∧ ∃ t : W →ₗ[R] V ⧸ P, t.comp u = P.mkQ := by
  have hs (z : V ⧸ P) (hz : P.liftQ u hp z ∈ radical R W) : z ∈ radical R (V ⧸ P) := by
    obtain ⟨v,rfl⟩ := P.mkQ_surjective z
    obtain ⟨w,hw,e⟩ := h v hz
    have hq : P.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hw
    simpa only [map_sub,hq,sub_zero] using sends P.mkQ e
  obtain ⟨t,ht⟩ := split (P.liftQ u hp) hs
  have e : t.comp u = P.mkQ := LinearMap.ext fun v => LinearMap.congr_fun ht (P.mkQ v)
  refine ⟨le_antisymm hp (fun v hv => ?_),t,e⟩
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change P.mkQ v = 0
  rw [← e,LinearMap.comp_apply,show u v = 0 from hv,map_zero]

end SharpPeriods.MixedStalks
