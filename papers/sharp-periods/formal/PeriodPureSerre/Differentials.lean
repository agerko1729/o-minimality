module

public import PeriodPureSerre.Frame

@[expose] public section

/-! # Dual Laurent weights for the actual differential transition -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureSerre
open PureCurve (P L incl reverse)
open PureBirkhoff (M D w e)
open LaurentPolynomial (T)
variable {J:Type} [Fintype J] [DecidableEq J]

variable {A B C:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]
    [Algebra P A] [Algebra P B] [Algebra L C]
    (f:A→ₐ[ℂ]C) (g:B→ₐ[ℂ]C)

variable {f g} [IsScalarTower ℂ P A] [IsScalarTower ℂ P B] [IsScalarTower ℂ L C]
    [IsDomain A] [IsDomain B] [IsDomain C] [Algebra.Smooth ℂ A] [Algebra.Smooth ℂ B] [Algebra.Smooth ℂ C]
open PureTrace (forms)
open PureCurve (affine torus)
attribute [local instance] PureTrace.action PureTrace.tower PureTrace.scalar AlgebraicBundleRelative.scalar

namespace Split
variable (r:Split f g J)
def functions : PureLaurent.Split r.d f g 0 where
  w:=((PureCurve.functions ℂ A).restrictScalars ℂ).trans (r.a.equivFun.restrictScalars ℂ)
  e:=((PureCurve.functions ℂ B).restrictScalars ℂ).trans (r.b.equivFun.restrictScalars ℂ)
  o:=((PureCurve.functions ℂ C).restrictScalars ℂ).trans (r.c.equivFun.restrictScalars ℂ)
  west x i:=by
    change r.c.equivFun (PureCurve.functions ℂ C (DeRham.pull f 0 x)) i=_
    rw [PureCurve.functor,r.cw];rfl
  east x i:=by
    change r.c.equivFun (PureCurve.functions ℂ C (DeRham.pull g 0 x)) i=_
    rw [PureCurve.functor,r.ce];rfl

end Split

variable {R:Type} [CommRing R] [Algebra ℂ R] [Algebra R A] [IsScalarTower ℂ R A]
    (b:Module.Basis J R A) (d:Derivation ℂ R R) (h:Bijective (forms b d))

def coeff : DeRham.Omega ℂ A 1≃ₗ[ℂ](J→R) :=
  ((LinearEquiv.ofBijective (forms b d) h).restrictScalars ℂ).trans (b.dualBasis.equivFun.restrictScalars ℂ)

omit [Algebra P A] [IsScalarTower ℂ P A] [IsDomain A] [Algebra.Smooth ℂ A] in
theorem coeff_eq (x i):coeff b d h x i=forms b d x (b i):=Module.Basis.dualBasis_repr _ _ _

namespace Split
variable (r:Split f g J)

def differentials : PureLaurent.Split (PureLaurent.dual r.d (Equiv.refl J)) f g 1 where
  w:=coeff _ _ (PureDifferent.verified.line r.a)
  e:=(coeff _ _ (PureDifferent.verified.line r.b)).trans (LinearEquiv.neg ℂ)
  o:=coeff _ _ (PureDifferent.verified.torus r.c)
  west x i:=by
    rw [coeff_eq,coeff_eq,←r.west]
    have k:=PureTrace.verified.natural r.a affine.D r.c incl f torus.D 1 PureMonic.Data.chain r.left r.wu x (r.a i)
    simpa only [one_mul] using k
  east x i:=by
    change coeff _ _ _ (DeRham.pull g 1 x) i=T (-2-r.d i)*reverse (-(coeff _ _ _ x i))
    rw [coeff_eq,coeff_eq]
    have k:=PureTrace.verified.natural r.b affine.D r.c reverse g torus.D (-T (-2)) PureHyperelliptic.chainR
      r.right r.eu x (r.b i)
    rw [r.east,map_smul,smul_eq_mul] at k
    apply (LaurentPolynomial.isUnit_T (r.d i)).mul_left_cancel
    rw [k,←mul_assoc,←LaurentPolynomial.T_add,show r.d i+(-2-r.d i)= -2 by omega,map_neg,mul_neg,neg_mul]

end Split
end SharpPeriods.PureSerre
