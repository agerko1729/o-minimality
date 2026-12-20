module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import PeriodPureProj.Scheme

@[expose] public section

/-! # Properness of nonzero finite-type standard-graded complex Proj -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureProj
open Koszul SmoothProj Schemes
variable {ι R : Type} [CommRing R] [Algebra ℂ R]
  (𝒜 : ℕ → Submodule ℂ R) [GradedRing 𝒜] (p : ι → R)
  (h : SharpPeriods.Proj.Standard ℂ p 𝒜) (S : Face ι)

include h
theorem onto_constants : Function.Surjective (constants 𝒜) := by
  intro x
  have e := (h 0).ge x.prop
  obtain ⟨y,hy,he⟩ := e
  rw [Coherent.forms_nat] at hy
  have eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    (Nat.le_zero.mp (MvPolynomial.IsHomogeneous.totalDegree_le hy))
  refine ⟨y.coeff 0,Subtype.ext ?_⟩
  change algebraMap ℂ R _ = x.val
  change MvPolynomial.aeval p y = x.val at he
  rw [eq,MvPolynomial.aeval_C] at he
  exact he

variable [Nontrivial R] [Algebra.FiniteType ℂ R]

theorem proper : IsProper (SmoothProj.structureMap 𝒜) := by
  have e : Bijective (constants 𝒜) := ⟨fun _ _ a => (algebraMap ℂ R).injective (congrArg Subtype.val a),
    onto_constants 𝒜 p h⟩
  have : IsIso (CommRingCat.ofHom (constants 𝒜)) := isIso_of_equiv (RingEquiv.ofBijective _ e)
  have : IsScalarTower ℂ (𝒜 0) R := ⟨fun a b c => by
    change (a • (b:R))*c = a • ((b:R)*c)
    rw [smul_mul_assoc]⟩
  have : Algebra.FiniteType (𝒜 0) R := Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  unfold SmoothProj.structureMap
  infer_instance

theorem compact : CompactSpace (space 𝒜).left := by
  have := proper 𝒜 p h
  exact QuasiCompact.compactSpace_of_compactSpace (SmoothProj.structureMap 𝒜)

end SharpPeriods.PureProj
