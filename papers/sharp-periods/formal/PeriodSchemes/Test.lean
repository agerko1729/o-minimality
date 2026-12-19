module

public import PeriodSchemes.Embedding

@[expose] public section

/-!
# Continuous families of affine points and the ring of continuous functions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings

namespace Test

variable {W : Type} [TopologicalSpace W] {R : Type} [CommRing R] [Algebra ℂ R]

/-- Every continuous family of affine complex points factors
through the spectrum of the ring of continuous functions. -/
def eval (w : W) : Character C(W,ℂ) := ContinuousMap.evalAlgHom ℂ ℂ w

theorem continuous_eval : Continuous (eval : W → Character C(W,ℂ)) :=
  (AffineRings.continuous_iff _).mpr (fun b => b.continuous)

def encode (v : C(W,Character R)) : R →ₐ[ℂ] C(W,ℂ) where
  toFun b := ⟨fun w => v w b,(AffineRings.continuous_eval b).comp v.continuous⟩
  map_one' := ContinuousMap.ext (fun w => map_one (v w))
  map_mul' b c := ContinuousMap.ext (fun w => map_mul (v w) b c)
  map_zero' := ContinuousMap.ext (fun w => map_zero (v w))
  map_add' b c := ContinuousMap.ext (fun w => map_add (v w) b c)
  commutes' b := ContinuousMap.ext (fun w => (v w).commutes b)

@[simp] theorem comp (v : C(W,Character R)) (w : W) : (eval w).comp (encode v) = v w :=
  AlgHom.ext (fun _ => rfl)

@[simp] theorem evaluate (v : C(W,Character R)) (w : W) : specMap (eval w) ≫ specMap (encode v) = specMap (v w) := by
  rw [← spec_comp,comp]

theorem ext {u v : affine C(W,ℂ) ⟶ affine R} (h : ∀ w : W, applyAt u (eval w) = applyAt v (eval w)) : u = v := by
  have he : algebraMapOf u = algebraMapOf v := by
    refine AlgHom.ext (fun b => ContinuousMap.ext (fun w => ?_))
    have hh := h w
    rw [affine_apply,affine_apply] at hh
    exact DFunLike.congr_fun (spec_inj hh) b
  rw [← spec_recover u,← spec_recover v,he]

end Test
end SharpPeriods.Schemes
