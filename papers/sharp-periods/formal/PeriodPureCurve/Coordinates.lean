module

public import PeriodPureCurve.Chain
public import PeriodSpecializationLaurent.Derivation

@[expose] public section

/-! # Differentiating the ordinary and reciprocal affine coordinates -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureCurve
open DeRham

open Polynomial LaurentPolynomial
abbrev P := Polynomial ℂ
abbrev L := LaurentPolynomial ℂ
def dx : Derivation ℂ P P := Polynomial.derivative'
def dt : Derivation ℂ L L where
  toLinearMap := SpecializationLaurent.operator (0 : Derivation ℂ ℂ ℂ) 1
  map_one_eq_zero' := by
    have h := SpecializationLaurent.base (0 : Derivation ℂ ℂ ℂ) 1 1
    rw [map_one] at h
    exact h
  leibniz' u v := by
    change SpecializationLaurent.operator _ _ _ = _
    rw [SpecializationLaurent.rule]
    simp only [smul_eq_mul]
    ring

theorem dx_X : dx X = 1 := Polynomial.derivative_X
theorem dt_T : dt (T 1) = 1 := by
  change (SpecializationLaurent.direction (0 : Derivation ℂ ℂ ℂ) 1).op (T 1) = 1
  rw [SpecializationLaurent.variable',map_one]

def affine : Generator ℂ P where
  D := dx
  form := KaehlerDifferential.D ℂ P X
  evaluates := (DFunLike.congr_fun dx.liftKaehlerDifferential_comp X).trans dx_X
  expands := chain_polynomial _ _ dx (AlgHom.id ℂ P) (by simp only [AlgHom.id_apply,dx_X,one_smul])

def torus : Generator ℂ L where
  D := dt
  form := KaehlerDifferential.D ℂ L (T 1)
  evaluates := (DFunLike.congr_fun dt.liftKaehlerDifferential_comp (T 1)).trans dt_T
  expands := chain_laurent _ _ dt (AlgHom.id ℂ L) (by simp only [AlgHom.id_apply,dt_T,one_smul])

def incl : P →ₐ[ℂ] L := Polynomial.aeval (T 1)
def reverse : P →ₐ[ℂ] L := Polynomial.aeval (T (-1))

theorem incl_X : incl X = T 1 := aeval_X _
theorem reverse_X : reverse X = T (-1) := aeval_X _

theorem dt_inv : dt (T (-1)) = -T (-2) := by
  change SpecializationLaurent.operator _ _ (AddMonoidAlgebra.single (-1) 1) = _
  rw [SpecializationLaurent.monomial]
  simp

theorem chain (f : P →ₐ[ℂ] L) (x : P) : dt (f x) = dt (f X) * f (dx x) := by
  have h := chain_polynomial dt (dt (f X)) dx f (by rw [dx_X,map_one,one_smul]) x
  rw [h,smul_eq_mul,mul_comm]

theorem affine_transition (f : P →ₐ[ℂ] L) (z : Omega ℂ P 1) :
    torus.coeff (pull f 1 z) = dt (f X) * f (affine.coeff z) :=
  affine.transition torus f _ (chain f) z

end SharpPeriods.PureCurve
