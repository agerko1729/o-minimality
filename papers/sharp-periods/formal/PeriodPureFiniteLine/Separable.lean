module

public import PeriodPureTrace

@[expose] public section

/-! # Separability of elements of a finite free extension of complex domains -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureFiniteLine
open PureTrace
open PureCurve (Generator)
variable {R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A)

attribute [local instance] action tower scalar
variable [IsDomain R] [IsDomain A]

open Polynomial

omit [IsDomain R] [Algebra ℂ R] [Algebra ℂ A] [IsScalarTower ℂ R A] [Fintype J] [DecidableEq J] in
include b in
theorem faithful : Injective (algebraMap R A):=by
  have:=Module.Free.of_basis b
  exact FaithfulSMul.algebraMap_injective R A

omit [Algebra ℂ A] [IsScalarTower ℂ R A] [DecidableEq J] in
include b in
theorem separable (x:A) : ∃f:Polynomial R,aeval x f=0 ∧ aeval x f.derivative≠0:=by
  have:=Module.Finite.of_basis b
  have:CharZero R:=charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  let S (n:ℕ):=∃f:Polynomial R,f≠0 ∧ f.natDegree=n ∧ aeval x f=0
  have h:∃n,S n:=by
    obtain ⟨p,v,k⟩:=IsIntegral.of_finite R x
    exact ⟨_,p,v.ne_zero,rfl,k⟩
  obtain ⟨f,a,d,k⟩:=Nat.find_spec h
  have t:f.natDegree≠0:=by
    intro z
    have r:=eq_C_of_natDegree_eq_zero z
    rw [r,aeval_C] at k
    exact a (r.trans (by rw [show f.coeff 0=0 from faithful b (k.trans (map_zero _).symm),map_zero]))
  refine ⟨f,k,fun u=>?_⟩
  have l:=Nat.find_min' h (show S f.derivative.natDegree from ⟨_,derivative_ne_zero.mpr t,rfl,u⟩)
  have e:=natDegree_derivative_lt t
  omega

variable (G:Generator ℂ R)

def root:Ω A:=(KaehlerDifferential.map ℂ ℂ R A) G.form

omit [IsDomain R] [IsDomain A] in
theorem image (r:R) : δ A (algebraMap R A r)=algebraMap R A (G.D r) • root (A:=A) G:=by
  rw [←KaehlerDifferential.map_D ℂ ℂ R A r,G.expands,map_smul,IsScalarTower.algebraMap_smul];rfl

omit [DecidableEq J] in
include b in
theorem point (x:A) : ∃a c:A,a≠0 ∧ a • δ A x=c • root (A:=A) G:=by
  obtain ⟨f,h,k⟩:=separable b x
  let q:Polynomial R→ₐ[ℂ] A:=(aeval x).restrictScalars ℂ
  have a (r:R):δ A (q (C r))=q (C (G.D r)) • root G:=by
    change δ A (aeval x (C r))=aeval x (C (G.D r)) • root G
    rw [aeval_C,aeval_C,image G]
  have v:=PureAdjunction.chain G (δ A) q (root G) (δ A x) a (congrArg (δ A) (aeval_X x)) f
  change δ A (aeval x f)=_ + aeval x f.derivative • δ A x at v
  rw [h,map_zero] at v
  refine ⟨_, -q (PureAdjunction.dx G f),k,?_⟩
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right v.symm

end SharpPeriods.PureFiniteLine
