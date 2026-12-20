module

public import PeriodBoundaryParameter.Marking

@[expose] public section

/-!
# Geometric rationality suffices without normalization or marking labels
-/

namespace SharpPeriods.BoundaryParameter

open Set Function Polynomial DeligneKummer

set_option autoImplicit false

noncomputable section

/-!
## A complete algebraic normalization certificate over the geometric generic fiber
-/

section d42generic

open scoped Classical TensorProduct
open BoundaryAffine (T right Data)
variable (A R E:Type)[CommRing A][CommRing R][Field E][Algebra ℂ A][Algebra ℂ R][Algebra ℂ E]
  [Algebra A R][Algebra A E][IsScalarTower ℂ A R][IsScalarTower ℂ A E]

abbrev reduced:=(T A R E)⧸(⊥:Ideal (T A R E)).radical
abbrev π : T A R E→ₐ[E]reduced A R E:=Ideal.Quotient.mkₐ E _
def Rational:Prop:=∃(_ : IsDomain (reduced A R E)),Nonempty (FractionRing (reduced A R E) ≃ₐ[E] RatFunc E)
def Proper (I:Ideal R):=∃v∈I,π A R E (right A R E v)≠0
def Presentation (I:Ideal R):Prop:=∃(n m:ℕ)(P:Poles E n)(M:Marks P m)(u:T A R E→ₐ[E]P.Ring),
    Nonempty (Data I M u)

variable [IsAlgClosed E][Algebra.FiniteType ℂ R](I:Ideal R)
theorem certificate (h:Rational A R E)(g:Proper A R E I):Presentation A R E I:=by
  obtain ⟨hd,⟨e⟩⟩:=h
  have:=hd
  have:=Algebra.FiniteType.of_restrictScalars_finiteType ℂ A R
  obtain ⟨U⟩:=rational e
  obtain ⟨v,hv,hv'⟩:=g
  obtain ⟨m,M,d,b,t,r,z⟩:=choose_marks U _ hv'
  let q:=π A R E
  have hq:Surjective q:=Ideal.Quotient.mk_surjective
  obtain ⟨c,hc⟩:=hq d
  let u:=U.a.comp q
  have eqn:u c=U.a d:=congrArg U.a hc
  refine ⟨_,m,_,M,u,⟨⟨U.finite.comp (RingHom.Finite.of_surjective _ hq),?_,c,?_,⟨v,hv,eqn.symm ▸ t⟩,eqn.symm ▸ r,eqn.symm ▸ z,?_,?_⟩⟩⟩
  · intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_eq_zero_iff U.a U.inj).mp ha)
  · intro x
    obtain ⟨a,ha⟩:=b x
    obtain ⟨y,rfl⟩:=hq a
    exact ⟨y,by rw [eqn];exact ha⟩
  · intro i j
    by_cases H:BoundaryAffine.collision M u i j
    · exact .inl H
    obtain ⟨a,ha⟩:=not_forall.mp H
    exact .inr ⟨a,isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ha)⟩
  intro i
  by_cases H:BoundaryAffine.marked I M u i
  · exact .inl H
  obtain ⟨a,ha⟩:=not_forall.mp H
  obtain ⟨b,hb⟩:=not_forall.mp ha
  exact .inr ⟨a,b,isUnit_iff_ne_zero.mpr hb⟩

end d42generic

/-!
## Geometric rationality suffices without normalization or marking labels
-/

section d42result

open scoped Classical TensorProduct
open BoundaryAffine (T right Data)
variable (A R E:Type)[CommRing A][CommRing R][Field E][Algebra ℂ A][Algebra ℂ R][Algebra ℂ E]
  [Algebra A R][Algebra A E][IsScalarTower ℂ A R][IsScalarTower ℂ A E]

theorem absolute (h:Rational A R E):Proper A R E ⊤:=by
  have:=h.choose
  exact ⟨1,trivial,by rw [map_one,map_one];exact one_ne_zero⟩

structure Claims:Prop where
  normalize : ∀{E R:Type}[Field E][CommRing R][Algebra E R][IsAlgClosed E][IsDomain R][Algebra.FiniteType E R],
    (FractionRing R ≃ₐ[E] RatFunc E) → Nonempty (Normalization (E:=E) (R:=R))
  field : ∀(A R E:Type)[CommRing A][CommRing R][Field E][Algebra ℂ A][Algebra ℂ R][Algebra ℂ E]
    [Algebra A R][Algebra A E][IsScalarTower ℂ A R][IsScalarTower ℂ A E]
    [IsAlgClosed E][Algebra.FiniteType ℂ R](I:Ideal R),Rational A R E →
      (Proper A R E I → Presentation A R E I) ∧ Presentation A R E ⊤

theorem verified : Claims where
  normalize:=fun e=>rational e
  field A R E _ _ _ _ _ _ _ _ _ _ _ _ I hr:=
    ⟨certificate A R E I hr,certificate A R E ⊤ hr (absolute A R E hr)⟩

end d42result

end
end SharpPeriods.BoundaryParameter
