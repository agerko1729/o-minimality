module

public import PeriodRelativeBettiStrata.Profile
public import PeriodAlgebraicPairs.Points

@[expose] public section

/-!
# Invertible linear shears and their polynomial pullbacks
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set MvPolynomial
open scoped Classical AffineRings

variable {m : ℕ} (u : Space (m+1))

def offset (z : Space m) : Space (m+1) := Fin.cons 0 z

def slopes (p : Space m × ℂ) : Space (m+1) := fun j => offset p.1 j + u j * p.2

def plane (h : u 0 ≠ 0) : Space m × ℂ ≃ₜ Space (m+1) where
  toFun := slopes u
  invFun x := (fun j => x j.succ - u j.succ * (x 0 / u 0),x 0 / u 0)
  left_inv := by
    rintro ⟨a,b⟩
    ext <;> simp [slopes,offset,h]
  right_inv x := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [slopes,offset,mul_div_cancel₀ _ h]
    · simp [slopes,offset]
  continuous_toFun := by
    apply continuous_pi
    intro j
    unfold slopes offset
    refine Fin.cases ?_ (fun i => ?_) j <;> simp only [Fin.cons_zero,Fin.cons_succ] <;> fun_prop
  continuous_invFun := by fun_prop

theorem eval_line (y : Space m) (w : ℂ) (p : Poly (m+1)) :
    (line (offset y) u p).eval w = MvPolynomial.eval (slopes u (y,w)) p := by
  have eq : (Polynomial.evalRingHom w).comp (line (offset y) u) = MvPolynomial.eval (slopes u (y,w)) :=
    MvPolynomial.ringHom_ext (by simp [line]) (by simp [line,slopes])
  exact DFunLike.congr_fun eq p

variable {R : Type} [CommRing R] [Algebra ℂ R]

def specialOffset : Fin (m+1) → vars R m := Fin.cons 0 MvPolynomial.X

def shear : vars R (m+1) →+* Polynomial (vars R m) :=
  eval₂Hom (Polynomial.C.comp MvPolynomial.C) fun j =>
    Polynomial.C (specialOffset j) + Polynomial.C (MvPolynomial.C (algebraMap ℂ R (u j))) * Polynomial.X

theorem shear_spec (x : Pt R) (y : Space m) (p : vars R (m+1)) :
    (shear u p).map (chart x y).toRingHom = line (offset y) u (spec x p) := by
  have he (i) : chart x y (specialOffset i) = offset y i := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [specialOffset,offset]
  have eq : (Polynomial.mapRingHom (chart x y).toRingHom).comp (shear u) =
      (line (offset y) u).comp (spec x) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [shear,line,spec,chart]
    · intro j
      simp [shear,line,spec,he,chart]
  exact DFunLike.congr_fun eq p

theorem evaluate (x : Pt R) (y : Space m) (z : ℂ) (p : vars R (m+1)) :
    ((shear u p).map (chart x y).toRingHom).eval z = chart x (slopes u (y,z)) p := by
  rw [shear_spec,eval_line,chart_eq]

theorem continuous_chart {B : Type} [TopologicalSpace B] {f : B → Pt R} {v : B → Space m}
    (h : Continuous f) (g : Continuous v) : Continuous (fun b => chart (f b) (v b)) := by
  refine (AffineRings.continuous_iff _).mpr fun p => ?_
  change Continuous (fun b => MvPolynomial.eval₂ (f b).toRingHom (v b) p)
  simp_rw [eval₂_eq]
  exact continuous_finsetSum _ fun _ _ =>
    ((AffineRings.continuous_eval _).comp h).mul (continuous_finsetProd _ fun i _ => ((continuous_apply i).comp g).pow _)

end SharpPeriods.RelativeBetti.Strata
