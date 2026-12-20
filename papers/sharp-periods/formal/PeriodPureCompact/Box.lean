module

public import PeriodSchemes
public import Mathlib.Topology.Algebra.MvPolynomial
public import PeriodPureProjective.Cover

@[expose] public section

/-! # The compact unit polydisc in affine coordinates on complex characters. -/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry Topology
open scoped Classical
namespace SharpPeriods.PureCompact
open Schemes Koszul SmoothProj
open scoped AffineRings
variable {m : ℕ}

variable {ι R : Type} [CommRing R] [Algebra ℂ R] (p : ι → R)
open MvPolynomial

def polynomial (ι : Type) : Character (MvPolynomial ι ℂ) ≃ₜ (ι → ℂ) where
  toFun x := x ∘ MvPolynomial.X
  invFun := aeval
  left_inv x := (aeval_unique x).symm
  right_inv f := funext fun i => aeval_X (R:=ℂ) f i
  continuous_toFun := continuous_pi fun i => AffineRings.continuous_eval (MvPolynomial.X i)
  continuous_invFun := (AffineRings.continuous_iff _).mpr fun v => by
    simp only [aeval_eq_eval]
    exact continuous_eval v

theorem closed (g : Surjective (aeval p : MvPolynomial ι ℂ →ₐ[ℂ] R)) :
    IsClosedEmbedding (fun x : Character R => x ∘ p) := by
  let f := (aeval p : MvPolynomial ι ℂ →ₐ[ℂ] R)
  let J := RingHom.ker f.toRingHom
  let e := AffineRings.surjHomeo J f g rfl
  have a := (polynomial ι).isClosedEmbedding.comp
    ((AffineRings.closed J).isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding)
  have eq : (polynomial ι) ∘ Subtype.val ∘ e = fun x : Character R => x ∘ p := by
    funext x i
    change x (aeval p (MvPolynomial.X i)) = _
    rw [aeval_X]
    rfl
  rwa [eq] at a

def box := {x : Character R | ∀i,‖x (p i)‖ ≤ 1}

theorem box_compact (g : Surjective (aeval p : MvPolynomial ι ℂ →ₐ[ℂ] R)) : IsCompact (box p) := by
  have a : IsCompact {x : ι→ℂ | ∀i, x i ∈ Metric.closedBall (0:ℂ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  simpa only [box,preimage_ofPred_eq,Function.comp_apply,Metric.mem_closedBall,dist_zero_right]
    using (closed p g).isCompact_preimage a
end SharpPeriods.PureCompact
