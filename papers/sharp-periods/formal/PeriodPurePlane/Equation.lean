module

public import PeriodPurePlane.Grading

@[expose] public section

/-! # The projective scheme of a homogeneous plane equation -/

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PurePlane
open MvPolynomial
variable {A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {n:ℕ}

open Koszul PureProj
variable {R:Type} [CommRing R] [Algebra ℂ R] {p:V R} {F:Poly}
open CategoryTheory AlgebraicGeometry Schemes
variable {m:ℕ}

variable (h:Presentation p F) (v:F.IsHomogeneous (m+1))

include h v in
theorem nontrivial : Nontrivial R:=by
  have e:aeval (0:V ℂ) F=0:=by
    have k:=scaling v axis 0
    simpa only [zero_mul,zero_pow (Nat.succ_ne_zero m),Pi.zero_def] using k
  exact (h.lift _ e).toRingHom.domain_nontrivial

structure Equation (m:ℕ) where
  F : Poly
  degree : F.IsHomogeneous (m+1)
  nonzero : F≠0

namespace Equation
variable (D:Equation m)

abbrev Z:=Poly ⧸ Ideal.span {D.F}
abbrev π:Poly→ₐ[ℂ]D.Z:=Ideal.Quotient.mkₐ ℂ _
abbrev axes:V D.Z:=fun j=>D.π (X j)
theorem evaluates : evalAt D.axes=D.π:=MvPolynomial.algHom_ext fun j=>aeval_X _ j

theorem presents : Presentation D.axes D.F where
  onto:=by rw [D.evaluates]; exact Ideal.Quotient.mk_surjective
  equation G:=by
    change evalAt D.axes G=0 ↔ _
    rw [D.evaluates]
    exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

instance : Nontrivial D.Z:=PurePlane.nontrivial D.presents D.degree
instance : Algebra.FiniteType ℂ D.Z:=Algebra.FiniteType.of_surjective _ D.presents.onto
abbrev grading:=grade D.axes
instance : GradedRing D.grading:=graded D.presents D.degree
abbrev scheme:=space D.grading
abbrev morphism:=PureAtlas.structureMap D.scheme
abbrev mark:=PureAtlas.mark D.scheme
abbrev normal : Proj.Standard ℂ D.axes D.grading:=standard _
instance proper : IsProper D.morphism.left:=PureProj.proper _ _ D.normal
instance compact : CompactSpace D.scheme.left:=PureProj.compact _ _ D.normal
instance points : CompactSpace (Point D.scheme):=PureCompact.projective _ _ (homogeneous _ D.normal) D.presents.onto

theorem hasAtlas : ∃H:PureMonic.Data m 1,Nonempty (PureDuo.Two D.scheme H.u H.v):=
  presented _ D.normal D.presents D.degree D.nonzero

end Equation
end SharpPeriods.PurePlane
