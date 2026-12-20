module

public import PeriodPureDifferent.Residue

@[expose] public section

/-! # Local parameters on the affine line and punctured line -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureDifferent
open PureTrace
open PureCurve (Generator)
variable {R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A)

attribute [local instance] action tower scalar


variable (G:Generator ℂ R)
variable (x:A→ₐ[ℂ]ℂ)
open PureFiniteLine (I)

def parameter (p:R→ₐ[ℂ]ℂ) (r:R) (dr:G.D r=1)
    (e:∀(S:Type)[CommRing S] [Algebra ℂ S] (g h:R→ₐ[ℂ]S),g r=h r → g=h):Parameter G p where
  r:=r-algebraMap ℂ R (p r)
  zero:=PureFiniteLine.centered p r
  unit:=by rw [map_sub,Derivation.map_algebraMap,sub_zero,dr]
  divides s h:=by
    let i:=Ideal.span {r-algebraMap ℂ R (p r)}
    let π:=Ideal.Quotient.mkₐ ℂ i
    let u:ℂ→ₐ[ℂ] R ⧸ i:=Algebra.ofId ℂ _
    have k:π r=u (p r):=by
      apply sub_eq_zero.mp
      change π r-algebraMap ℂ (R ⧸ i) (p r)=0
      rw [←π.commutes,←map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (mem_singleton _))
    have v:π s=0:=by rw [e _ π (u.comp p) k,AlgHom.comp_apply,h,map_zero]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp v)

open PureCurve (P L affine torus)
def polynomial (p:P→ₐ[ℂ]ℂ):Parameter affine p:=
  parameter affine p Polynomial.X PureCurve.dx_X (fun _ _ _ _ _e k=>Polynomial.algHom_ext k)

def laurent (p:L→ₐ[ℂ]ℂ):Parameter torus p:=
  parameter torus p (LaurentPolynomial.T 1)
    (by have t:=PureMonic.Data.chain Polynomial.X;rw [PureCurve.incl_X,show affine.D Polynomial.X=1 from PureCurve.dx_X,map_one,one_mul] at t;exact t)
    (fun _ _ _ u v k=>PurePlane.extL u v k)

end SharpPeriods.PureDifferent
