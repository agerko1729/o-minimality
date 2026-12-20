module

public import PeriodMarkedScheme.Rational

@[expose] public section

/-!
# Unipotence and normalized logarithm on every actual scheme loop
-/

noncomputable section

namespace SharpPeriods.MarkedScheme

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)


variable [Smooth (affine B).hom]
open RelativeBetti.Monodromy (forms)
open MarkedWeights (centers)
open RelativeBetti.Monodromy (Killed rank exponent positive)
open AdmissibleBetti (TC NC)
variable {x : Pt B} (γ : Path x x)

theorem difference (v : (model M).V x) :
    (TC (pair M) γ-1) (read M x v)=read M x (MarkedWeights.N (model M) γ v) := by
  rw [← MarkedWeights.difference]
  change forms (pair M) γ (read M x v)-read M x v=read M x ((model M).move γ v-v)
  rw [natural,map_sub]

theorem square : (TC (pair M) γ-1)^2=0 := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨v,rfl⟩ := (read M x).surjective z
  change (TC (pair M) γ-1) ((TC (pair M) γ-1) (read M x v))=0
  rw [difference,difference,show MarkedWeights.N (model M) γ (MarkedWeights.N (model M) γ v)=0
    from MarkedWeights.kills _ _ _ (MarkedWeights.lowers _ _ _ v),map_zero]

theorem killed : Killed (forms (pair M) γ) (exponent (rank (pair M) x)) (rank (pair M) x) := by
  have h : Killed (forms (pair M) γ) 1 2 := by
    change (TC (pair M) γ^1-1)^2=0
    rw [pow_one,square]
  have t := h.refine (by decide) ((pair M).lattice.full x)
    (fun a => (RationalHodge.lattice (pair M) γ 1 γ.target a).mpr)
  have e : Module.finrank ℂ (V M x)=rank (pair M) x := Subspace.dual_finrank_eq
  rwa [e] at t

theorem log : NC (pair M) γ=TC (pair M) γ-1 := by
  have h : (TC (pair M) γ ^ 1-1)^2=0 := by rw [pow_one,square]
  rw [NC,AdmissibleOperator.normalized,AdmissibleLog.independent (positive _).ne' one_ne_zero
    (killed M γ) h,MarkedWeights.log_two (square M γ)]


end SharpPeriods.MarkedScheme
