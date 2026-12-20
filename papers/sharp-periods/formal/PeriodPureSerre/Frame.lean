module

public import PeriodPureSerre.Basis

@[expose] public section

/-! # Diagonal transition frames on two affine charts -/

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

structure Frame (J:Type) where
  a:Module.Basis J P A
  b:Module.Basis J P B
  c:Module.Basis J L C
  left:∀x,f (algebraMap P A x)=algebraMap L C (incl x)
  right:∀x,g (algebraMap P B x)=algebraMap L C (reverse x)
  west:∀i,f (a i)=c i

structure Raw (J:Type) extends Frame f g J where
  d:Module.Basis J L C
  east:∀i,g (b i)=d i

structure Split (J:Type) extends Frame f g J where
  d:J→ℤ
  east:∀i,g (b i)=(T (d i):L) • c i

variable {f g}

theorem split (r:Raw f g J): Nonempty (Split f g J):=by
  let U:=PureTrace.transition r.b r.c g
  obtain ⟨W,E,d,h,k,t⟩:=PureBirkhoff.factor U (transfer r.b r.c g r.d r.east)
  let a:=change r.a W h
  let b:=change r.b E k
  let c:=change r.c (w W) (h.map w)
  have wa (i):f (a i)=c i:=by
    change f (change r.a W h i)=change r.c _ _ i
    rw [column,column,map_sum]
    refine Finset.sum_congr rfl fun j _=>?_
    rw [PureTrace.equivariant incl f r.left,r.west];rfl
  have eb (i):g (b i)=(T (d i):L) • c i:=by
    apply r.c.equivFun.injective
    funext j
    rw [map_smul,Pi.smul_apply,smul_eq_mul,coord,transform r.b r.c reverse g r.right]
    change (U*e E) j i=_
    rw [t,Matrix.mul_diagonal,mul_comm]
  exact ⟨⟨a,b,c,r.left,r.right,wa⟩,d,eb⟩

namespace Split
variable (r:Split f g J)
theorem w : PureTrace.transition r.a r.c f=1 :=by
  rw [diagonal r.a r.c f (fun _=>1) (by simp only [one_smul,r.west,implies_true]),Matrix.diagonal_one]

theorem e : PureTrace.transition r.b r.c g=D r.d:=diagonal r.b r.c g _ r.east

theorem wu : IsUnit (PureTrace.transition r.a r.c f):=by rw [r.w];exact isUnit_one

theorem eu : IsUnit (PureTrace.transition r.b r.c g):=by
  rw [r.e,Matrix.isUnit_iff_isUnit_det,Matrix.det_diagonal]
  exact IsUnit.prod_iff.mpr fun i _=> LaurentPolynomial.isUnit_T _

theorem cw (x:A) (i):r.c.equivFun (f x) i=incl (r.a.equivFun x i):=by
  rw [PureTrace.coordinates r.a r.c incl f r.left,r.w,Matrix.one_mulVec];rfl

theorem ce (x:B) (i):r.c.equivFun (g x) i=T (r.d i)*reverse (r.b.equivFun x i):=by
  rw [PureTrace.coordinates r.b r.c reverse g r.right,r.e,Matrix.mulVec_diagonal];rfl

end Split
end SharpPeriods.PureSerre
