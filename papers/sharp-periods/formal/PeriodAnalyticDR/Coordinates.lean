module

public import PeriodAnalyticDR.Patch
public import PeriodAnalyticDR.Frame

@[expose] public section

/-!
# Local coordinates recover arbitrary probe values
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.AnalyticDR

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeSheaf
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}

variable {k : ℕ} {x : Points X} {s t : Forms F k}

variable {y : Points X}

open scoped BigOperators
namespace Patch

variable (B : Patch F)

theorem expand' (hx : B.Good x) (s : Field M) (g : Dual M x) :
    s x g = ∑ i, B.dual i x g * s x (B.vector i x) := by
  nth_rw 1 [← expand B.D s hx.mem]
  rw [Finset.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [component_section, LinearMap.smul_apply]
  exact mul_comm (s x (B.vector i x)) (B.dual i x g)

variable (h : ∀ᶠ y in 𝓝 x, B.Good y) (a : TangentProbe F x)
variable (e : Term F k)

include h in
theorem chain (he : e.valid x) (i : Fin B.D.r) :
    fderiv ℂ (e.u ∘ a.p) a.z =
      (fderiv ℂ (e.u ∘ B.p) (B.u x)).comp (fderiv ℂ (B.u ∘ a.p) a.z) := by
  have hx := h.self_of_nhds
  have w : (e.u ∘ B.p) ∘ (B.u ∘ a.p) =ᶠ[𝓝 a.z] e.u ∘ a.p :=
    ((approaches a).eventually h).mono fun _ hz => congrArg e.u hz.inverse
  have c : (B.u ∘ a.p) a.z = B.u x := congrArg B.u a.center
  have ht : DifferentiableAt ℂ (e.u ∘ B.p) (B.u x) :=
    (he.2.2 (B.probe hx i)).differentiableAt
  rw [← w.fderiv_eq, fderiv_comp _ (c.symm ▸ ht) (hx.coord a).differentiableAt, c]

theorem term_coords (he : e.valid x) (v : Fin k → Vec a.n) :
    e.eval x a v = ∑ i, B.dual i x (a.g x) * e.eval x (B.probe h.self_of_nhds i)
      (fun j => fderiv ℂ (B.u ∘ a.p) a.z (v j)) := by
  change e.b x (a.g x) * e.w (e.u x) (fun j => fderiv ℂ (e.u ∘ a.p) a.z (v j)) = _
  rw [B.expand' h.self_of_nhds, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, B.chain h a e he i]
  rfl

/-- Ordinary alternating forms in one local trivialization
determine an analytic form on all probes, of every dimension. -/
theorem reconstruct (hs : LocalForm F k x s) (v : Fin k → Vec a.n) :
    s x a v = ∑ i, B.dual i x (a.g x) * s x (B.probe h.self_of_nhds i)
      (fun j => fderiv ℂ (B.u ∘ a.p) a.z (v j)) := by
  induction hs with
  | zero => simp
  | add _ _ p q => simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, mul_add,
      Finset.sum_add_distrib, ← p, ← q]
  | smul c _ p =>
    simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, p, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  | congr _ e p => rw [← e.self_of_nhds]; exact p
  | term e he => exact term_coords B h a e he.self_of_nhds v

end Patch

end SharpPeriods.AnalyticDR
