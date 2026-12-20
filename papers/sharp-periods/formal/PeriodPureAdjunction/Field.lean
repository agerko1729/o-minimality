module

public import PeriodPureDuo
public import Mathlib.RingTheory.Derivation.MapCoeffs

@[expose] public section

/-! # The Hamiltonian vector field tangent to a polynomial hypersurface -/

noncomputable section

open Function Set
open scoped Classical
namespace SharpPeriods.PureAdjunction
open Polynomial PureCurve
variable {R S:Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (B:Generator ℂ R) (f:Polynomial R)

abbrev dx : Derivation ℂ R[X] R[X] := PolynomialModule.equivPolynomialSelf.compDer B.D.mapCoeffs
abbrev dy (R:Type) [CommRing R] [Algebra ℂ R] : Derivation ℂ R[X] R[X] := derivative'.restrictScalars ℂ

theorem dx_C (a:R) : dx B (C a)=C (B.D a) := by simp [dx,←monomial_zero_left]
theorem dx_X : dx B X=0 := by simp [dx]
theorem dy_C (a:R) : dy R (C a)=0 := derivative_C
theorem dy_X : dy R X=1 := derivative_X

theorem chain {M:Type} [AddCommGroup M] [Module S M] [Module ℂ M]
    (D:Derivation ℂ S M) (q:R[X]→ₐ[ℂ] S) (u v:M)
    (a:∀r,D (q (C r))=q (C (B.D r)) • u) (b:D (q X)=v) (p:R[X]) :
    D (q p)=q (dx B p) • u + q (dy R p) • v := by
  induction p using Polynomial.induction_on with
  | C r => rw [a,dx_C,dy_C,map_zero,zero_smul,add_zero]
  | add p q h k => simp only [map_add,h,k,add_smul];abel
  | monomial n r h =>
    rw [pow_succ,←mul_assoc,map_mul,Derivation.leibniz,b,h,
      Derivation.leibniz (dx B) (C r*X^n) X,Derivation.leibniz (dy R) (C r*X^n) X,dx_X,dy_X]
    simp only [smul_eq_mul,mul_zero,zero_add,mul_one,map_mul,map_add,add_smul,mul_smul,smul_add]
    abel

abbrev A := AdjoinRoot f
abbrev q : R[X]→ₐ[ℂ] A f := (AdjoinRoot.mkₐ f).restrictScalars ℂ
abbrev c : R→ₐ[ℂ] A f := IsScalarTower.toAlgHom ℂ R (A f)
abbrev y := AdjoinRoot.root f
theorem q_C (r:R):q f (C r)=c f r:=rfl
theorem q_X:q f X=y f:=rfl
theorem q_f:q f f=0:=AdjoinRoot.mk_eq_zero.mpr dvd_rfl

def fx := q f (dx B f)
def fy := q f (dy R f)
def field : Derivation ℂ R[X] R[X] := dy R f • dx B - dx B f • dy R
theorem field_eq (p) : field B f p = dy R f*dx B p - dx B f*dy R p:=rfl

theorem stable (p:R[X]) (h:q f p=0) : q f (field B f p)=0 := by
  obtain ⟨t,rfl⟩:=AdjoinRoot.mk_eq_zero.mp h
  rw [Derivation.leibniz,field_eq B f f,mul_comm (dy R f),sub_self,smul_zero,add_zero,smul_eq_mul,map_mul,q_f,zero_mul]

theorem onto : Surjective (q f) := AdjoinRoot.mk_surjective

def D : Derivation ℂ (A f) (A f) :=
  Derivation.liftOfSurjective (f:=q f) (onto f) (stable B f)

theorem derivative_eq (p) : D B f (q f p)=fy f*q f (dx B p) - fx B f*q f (dy R p) := by
  rw [D,Derivation.liftOfSurjective_apply,field_eq,map_sub,map_mul,map_mul];rfl

theorem D_c (r:R) : D B f (c f r)=c f (B.D r)*fy f:=by
  rw [←q_C,derivative_eq,dx_C,dy_C,map_zero,mul_zero,sub_zero,q_C,mul_comm]
theorem D_y : D B f (y f)= -fx B f:=by rw [←q_X,derivative_eq,dx_X,dy_X,map_zero,map_one,mul_zero,mul_one,zero_sub]

end SharpPeriods.PureAdjunction
