module

public import PeriodCurveTest.Derivatives

@[expose] public section

/-!
# Differential equations on the conjugate factors of a restriction of scalars
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open Descent Matrix

section Map

variable {L : Type} [Field L] {m r : ℕ} (δ : RingDerivative L)
  (U : Matrix (Fin m) (Fin r) L) (A : Matrix (Fin m) (Fin m) L) (B : Matrix (Fin r) (Fin r) L)

def acts (x : Row L m) := (fun i => δ.op (x i)) + x ᵥ* A

theorem acts_map (h : U.map δ.op + U * B = A * U) (x : Row L m) :
    acts δ B (x ᵥ* U) = acts δ A x ᵥ* U := by
  have he : (fun j => δ.op ((x ᵥ* U) j)) = (fun i => δ.op (x i)) ᵥ* U + x ᵥ* U.map δ.op := by
    funext j
    change δ.op (∑ i, x i * U i j) = (∑ i, δ.op (x i) * U i j) + ∑ i, x i * δ.op (U i j)
    simp only [map_sum,δ.product,Finset.sum_add_distrib]
  rw [acts,he,acts,add_vecMul,vecMul_vecMul,vecMul_vecMul,add_assoc,← vecMul_add,h]

end Map

section Transition

variable {K F L M : Type} [Field K] [Field F] [Field L]
  [Algebra K F] [Algebra K L]
  [AddCommGroup M] [Module K M] [Module F M] [IsScalarTower K F M]
  {n m r : ℕ} (V : Basis K M m) (W : Basis F M r) (f : F →ₐ[K] L)
  {D : Calculus K (Fin n)} {H : Calculus F (Fin n)} (B : Connection H M) (h : Extends H D)
  (δ : RingDerivative L) (v : Fin n → L)

def pullMatrix (f : K →+* L) (v : Fin n → L) (A : Fin n → Matrix (Fin m) (Fin m) K) :=
  ∑ i, v i • (A i).map f

omit [Algebra K L] in
theorem pullMatrix_apply (g : K →+* L) (A : Fin n → Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    pullMatrix g v A i j = ∑ k, v k * g (A k i j) := by
  simp [pullMatrix,Matrix.sum_apply]

theorem transition (hb : ∀ x, δ.op (f x) = ∑ i, v i * f (H.diff i x)) :
    let U := (rows V W).map f
    U.map δ.op + U * pullMatrix f.toRingHom v (B.matrix W) =
      pullMatrix (algebraMap K L) v ((B.restrict h).matrix V) * U := by
  let U := rows V W
  have he : (U.map f).map δ.op = ∑ i, v i • (U.map (H.diff i)).map f := by
    ext a b
    simpa only [Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using hb (U a b)
  have hr (i) : (U.map (H.diff i)).map f + U.map f * (B.matrix W i).map f =
      (((B.restrict h).matrix V i).map (algebraMap K L)) * U.map f := by
    have hh := Descent.intertwines V W B h i
    ext a b
    have hy := congrArg (fun Z : Matrix (Fin m) (Fin r) F => f (Z a b)) hh
    simpa only [Matrix.add_apply,Matrix.map_apply,Matrix.mul_apply,Matrix.of_apply,map_add,map_sum,map_mul,
      f.commutes] using hy
  change (U.map f).map δ.op + U.map f * (∑ i, v i • (B.matrix W i).map f) =
    (∑ i, v i • ((B.restrict h).matrix V i).map (algebraMap K L)) * U.map f
  rw [he,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul,Matrix.smul_mul,← smul_add,hr]

end Transition

end SharpPeriods.CurveTest
