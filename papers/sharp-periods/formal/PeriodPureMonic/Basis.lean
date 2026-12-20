module

public import PeriodPureAdjunction
public import PeriodPureLaurent

@[expose] public section

/-! # Coordinates of finite monic algebras under changes of variable -/

noncomputable section

open Function Set
open scoped Classical
namespace SharpPeriods.PureMonic
open Polynomial PureCurve PureAdjunction
variable {R S:Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (B:Generator ℂ R) (f:Polynomial R)

structure Degree (n:ℕ) (f:R[X]) : Prop where
  monic : f.Monic
  length : f.natDegree=n

namespace Degree
variable {f} {n:ℕ} (d:Degree n f)

def basis : Module.Basis (Fin n) R (A f) :=
  (AdjoinRoot.powerBasis' d.monic).basis.reindex (finCongr ((AdjoinRoot.powerBasis'_dim _).trans d.length))

omit [Algebra ℂ R] in
theorem basis_eq (i:Fin n) : d.basis i=y f^i.val:=by
  rw [basis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow,AdjoinRoot.powerBasis'_gen];rfl

def terms : A f ≃ₗ[ℂ] (Fin n→R) := d.basis.equivFun.restrictScalars ℂ

theorem sum (x:Fin n→R) : d.terms.symm x=∑i,c f (x i)*y f^i.val:=by
  change d.basis.equivFun.symm x=_
  simp only [Module.Basis.equivFun_symm_apply,basis_eq,Algebra.smul_def]
  rfl

theorem scale (s:R) (x:A f) (i:Fin n) : d.terms (c f s*x) i=s*d.terms x i:=by
  have t:=congrFun (d.basis.equivFun.map_smul s x) i
  rw [Algebra.smul_def] at t
  exact t

variable {p:R→ₐ[ℂ]S} {w k:S} {g:S[X]} (a:Degree n g) (h:Change f g p w k)

theorem transport (x:A f) (i:Fin n) : a.terms (h.map x) i=w^i.val*p (d.terms x i):=by
  let v:=d.terms x
  let u:=fun j:Fin n=>w^j.val*p (v j)
  have e:h.map (d.terms.symm v)=a.terms.symm u:=by
    rw [sum,sum,map_sum]
    refine Finset.sum_congr rfl fun j _=>?_
    simp only [u,map_mul,map_pow,Change.left,Change.right,mul_pow]
    ring
  rw [show d.terms.symm v=x from d.terms.symm_apply_apply _] at e
  rw [e,LinearEquiv.apply_symm_apply]

include d in
theorem pushed [Nontrivial S] (p:R→ₐ[ℂ] S) : Degree n (mapAlgHom p f) :=
  ⟨d.monic.map _,(d.monic.natDegree_map _).trans d.length⟩

end Degree
end SharpPeriods.PureMonic
