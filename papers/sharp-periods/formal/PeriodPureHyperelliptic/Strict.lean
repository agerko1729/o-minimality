module

public import PeriodPureHyperelliptic.Degeneration
public import PeriodPureHyperelliptic.Rows

@[expose] public section

/-! # A vanishing residue proves degeneration for quadratic curves -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureHyperelliptic
open PureCurve
open PureDouble LaurentPolynomial

theorem residue (z : L) : (dt z).coeff (-1) = 0 := by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hu,hv,add_zero]
  | single n a =>
    change (SpecializationLaurent.operator (0 : Derivation ℂ ℂ ℂ) 1 (AddMonoidAlgebra.single n a)).coeff (-1) = 0
    rw [SpecializationLaurent.monomial]
    by_cases h : n=0
    · subst n;simp
    change (AddMonoidAlgebra.single n 0 + AddMonoidAlgebra.single (n-1) (↑n*1*a) : L).coeff (-1) = 0
    rw [AddMonoidAlgebra.single_zero,zero_add,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,
      ite_eq_right (by omega)]

theorem no_gap (z : L) : gap (-2) (dt z) = 0 := by
  funext j
  change (dt z).coeff (position j) = 0
  have h := between j
  rw [show position j = -1 by omega,residue]

namespace Data
variable {g : ℕ} (H : Data g)

theorem constants {x y : H.R} (h : H.u x = H.v y) :
    ∃ a:ℂ,x=algebraMap ℂ H.R a ∧ y=algebraMap ℂ H.R a := by
  rw [u_eq,v_eq] at h
  obtain ⟨a,hx,hy⟩ := PureCurve.constants (congrArg QuadraticAlgebra.re h)
  obtain ⟨tx,ty⟩ := negative (s:=weight g) (by unfold weight;omega) (congrArg QuadraticAlgebra.im h)
  rw [IsScalarTower.algebraMap_eq ℂ P H.R]
  exact ⟨a,QuadraticAlgebra.ext hx tx,QuadraticAlgebra.ext hy ty⟩

theorem closed (x y : DeRham.Omega ℂ H.R 0) (h : DeRham.pull H.u 0 x = DeRham.pull H.v 0 y) :
    DeRham.d ℂ H.R 0 x = 0 ∧ DeRham.d ℂ H.R 0 y = 0 := by
  have t := congrArg (PureCurve.functions ℂ H.A) h
  rw [functor,functor] at t
  obtain ⟨a,hx,hy⟩ := H.constants t
  constructor
  · apply H.B.coeff.injective;rw [H.B.deriv,hx,Derivation.map_algebraMap,map_zero]
  apply H.B.coeff.injective;rw [H.B.deriv,hy,Derivation.map_algebraMap,map_zero]

theorem exacts (z) : ∃ x y,DeRham.pull H.v 1 y - DeRham.pull H.u 1 x = DeRham.d ℂ H.A 0 z := by
  let v := H.forms.j (DeRham.d ℂ H.A 0 z)
  have a : v.2 = -dt (PureCurve.functions ℂ H.A z).re := by
    change (-H.C.coeff (DeRham.d ℂ H.A 0 z)).im = _
    rw [H.C.deriv,QuadraticAlgebra.im_neg]
    rfl
  have e : v ∈ (deltas (canonical g) (-2)).range := by
    rw [ranges]
    change (gap (canonical g) v.1,gap (-2) v.2) = 0
    rw [a,map_neg,no_gap,neg_zero,(gap_zero _ _).mpr (splits _ (by unfold canonical;omega) v.1)]
    rfl
  obtain ⟨q,hq⟩ := e
  obtain ⟨⟨x,y⟩,rfl⟩ := H.forms.w.surjective q
  exact ⟨x,y,H.forms.j.injective ((H.forms.eq x y).trans hq)⟩

theorem strict {A : AlgebraicPairs.Covering 2 ℂ} [∀i,Algebra ℂ (A.ring i)] [PureSpan.Compatible A]
    (B : PureSpan.Charts A H.u H.v) : (PureForms.filtration (PureSpan.S A)).Strict :=
  (of_charts A B H.curve H.closed H.exacts).strict

end Data
end SharpPeriods.PureHyperelliptic
