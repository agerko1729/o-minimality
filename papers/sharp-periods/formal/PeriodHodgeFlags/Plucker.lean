module

public import PeriodHodgeWeights
public import PeriodHodgeCoordinates

@[expose] public section

/-!
# Maximal minors of a frame for a complex subspace
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeFlags

open Hodge
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n r : ℕ}
  (E : Module.Basis (Fin n) ℂ V) (b : Fin r → V)

def evaluate : Module.Dual ℂ V →ₗ[ℂ] Vec r := LinearMap.pi fun i => LinearMap.applyₗ (b i)

def matrix (f : Fin r → Fin n) := HodgeWeights.matrix (evaluate b) E.dualBasis f

theorem matrix_eq (f : Fin r → Fin n) (i j : Fin r) :
    matrix E b f i j = E.equivFun (b i) (f j) := by
  change E.dualBasis (f j) (b i) = _
  exact Module.Basis.dualBasis_apply _ _ _

def plucker (f : Fin r → Fin n) := (matrix E b f).det

theorem onto (h : LinearIndependent ℂ b) : Surjective (evaluate b) := by
  let B := Module.Basis.span h
  intro w
  obtain ⟨v,hv⟩ := LinearMap.dualMap_surjective_of_injective
    ((Submodule.span ℂ (range b)).subtype_injective) (B.constr ℂ w)
  refine ⟨v,funext fun i => ?_⟩
  have e := LinearMap.congr_fun hv (B i)
  rw [Module.Basis.constr_basis] at e
  change v (B i).val = w i at e
  rwa [show (B i).val = b i from Module.Basis.coe_span_apply _ _] at e

theorem pivot (h : LinearIndependent ℂ b) : ∃ f,plucker E b f ≠ 0 :=
  HodgeWeights.pivot (evaluate b) E.dualBasis (onto b h)

theorem indices {f : Fin r → Fin n} (h : plucker E b f ≠ 0) : Function.Injective f := by
  have hi := Matrix.mulVec_injective_iff.mp (HodgeWeights.injective (evaluate b) E.dualBasis f h)
  intro i j he
  apply hi.injective
  exact congrArg (fun k => evaluate b (E.dualBasis k)) he

end SharpPeriods.HodgeFlags
