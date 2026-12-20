module

public import PeriodBoundaryGeneric.Cover

@[expose] public section

/-!
# One open works for every specified closed marking
-/

namespace SharpPeriods.BoundaryGeneric

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer

set_option autoImplicit false

noncomputable section

/-!
## Both admissibility tests on a uniform dense principal open
-/

section d44generic

open scoped Classical Schemes TensorProduct AffineRings
open Schemes (affine principal specMap)
open BoundaryAffine (T Ready inc map)
open BoundaryFinite (restrict Cover DenseCover)
open BoundaryParameter (Rational Proper)
open BoundarySpreading (Base HasData)
variable {A R E:Type}[CommRing A][CommRing R][Field E]
  [Algebra ℂ A][Algebra ℂ R][Algebra ℂ E][Algebra A E][Algebra A R][IsScalarTower ℂ A E][IsScalarTower ℂ A R]
  [IsDomain A][Algebra (FractionRing A) E][IsScalarTower A (FractionRing A) E]
  [Algebra.IsAlgebraic (FractionRing A) E]
variable [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R](I:Ideal R)


def On (s:A):Prop:=∃ (_:Smooth (affine (Localization.Away s)).hom),Ready R (principal s) I
def Holds (r:A):Prop:=r≠0 ∧ ∀s:A,r∣s → s≠0 → On I s
theorem data (hp:BoundaryParameter.Presentation A R E I):∃r:A,Holds I r:=by
  obtain ⟨w,hw⟩:=BoundarySpreading.spread I hp incl
  obtain ⟨r,hr,h⟩:=packet (A:=A) w
  refine ⟨r,hr,fun s hs hn=>?_⟩
  obtain ⟨U⟩:=h s hs hn
  obtain ⟨_,_,_,_,_,⟨D⟩⟩:=hw U.U U.contains U.flat
  have:=U.source
  have:=U.target
  have:=U.cover.finite
  have:=U.cover.etale
  exact ⟨U.target,BoundaryAffine.ready (principal s) (specMap U.f) U.diagram U.cover.onto D⟩

variable [IsAlgClosed E]
theorem rational (h:Rational A R E)(t:Proper A R E I):∃r:A,Holds I r:=
  data I (BoundaryParameter.certificate A R E I h t)

variable (A R)
abbrev FieldOf:=AlgebraicClosure (FractionRing A)
def Geometric:=Rational A R (FieldOf A)
def Marking:=Proper A R (FieldOf A) I

theorem marked (h:Geometric A R)(t:Marking A R I):∃r:A,Holds I r:=rational I h t
theorem absolute (h:Geometric A R):∃r:A,Holds (⊤:Ideal R) r:=
  rational _ h (BoundaryParameter.absolute _ _ _ h)

end d44generic

/-!
## One open works for every specified closed marking
-/

section d44family

open scoped Classical Schemes TensorProduct AffineRings
open Schemes (affine principal specMap)
open BoundaryAffine (T Ready inc map)
open BoundaryFinite (restrict Cover DenseCover)
open BoundaryParameter (Rational Proper)
open BoundarySpreading (Base HasData)
variable {A R E:Type}[CommRing A][CommRing R][Field E]
  [Algebra ℂ A][Algebra ℂ R][Algebra ℂ E][Algebra A E][Algebra A R][IsScalarTower ℂ A E][IsScalarTower ℂ A R]
  [IsDomain A][Algebra (FractionRing A) E][IsScalarTower A (FractionRing A) E]
  [Algebra.IsAlgebraic (FractionRing A) E]
variable [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R](I:Ideal R)


omit [Algebra.FiniteType ℂ A] in
theorem dense (r:A)(hr:r≠0):Dense (range (principal r).left):=by
  rw [Schemes.principal_range]
  exact (PrimeSpectrum.basicOpen r).isOpen.dense ⟨(⟨⊥,inferInstance⟩:PrimeSpectrum A),hr⟩

theorem simultaneous (h:Geometric A R)(J:Finset (Ideal R))(g:∀v∈J,Marking A R v):
    ∃r:A,Dense (range (principal r).left) ∧ Holds (⊤:Ideal R) r ∧ ∀v∈J,Holds v r:=by
  let U:=insert (⊤:Ideal R) J
  have p (v:U):∃r:A,Holds v.val r:=by
    rcases Finset.mem_insert.mp v.prop with a|a
    · rw [a];exact absolute A R h
    exact marked A R _ h (g _ a)
  choose d hd using p
  let r:=∏v,d v
  have hr:r≠0:=Finset.prod_ne_zero_iff.mpr fun v _=>(hd v).1
  have hp (v:U):Holds v.val r:=
    ⟨hr,fun s hs=>(hd v).2 s ((Finset.dvd_prod_of_mem _ (Finset.mem_univ v)).trans hs)⟩
  exact ⟨r,dense r hr,hp ⟨⊤,Finset.mem_insert_self ..⟩,fun v hv=>hp ⟨v,Finset.mem_insert_of_mem hv⟩⟩

structure Claims:Prop where
  geometric:∀{A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R][Algebra A R][IsScalarTower ℂ A R]
    [IsDomain A][Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R],
    Geometric A R → ∀J:Finset (Ideal R),(∀v∈J,Marking A R v) →
      ∃r:A,Dense (range (principal r).left) ∧ Holds (⊤:Ideal R) r ∧ ∀v∈J,Holds v r
  field:∀{A R E:Type}[CommRing A][CommRing R][Field E]
    [Algebra ℂ A][Algebra ℂ R][Algebra ℂ E][Algebra A E][Algebra A R][IsScalarTower ℂ A E][IsScalarTower ℂ A R]
    [IsDomain A][Algebra (FractionRing A) E][IsScalarTower A (FractionRing A) E]
    [Algebra.IsAlgebraic (FractionRing A) E][Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]
    (I:Ideal R),BoundaryParameter.Presentation A R E I → ∃r:A,Holds I r

theorem verified : Claims:=⟨@simultaneous,@data⟩

end d44family

end
end SharpPeriods.BoundaryGeneric
