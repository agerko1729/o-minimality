module

public import PeriodBoundaryFamily.Algebra

@[expose] public section

/-!
# Exact description of the closed relative locus, including the absolute case
-/

namespace SharpPeriods.BoundaryFamily

open Set Function Filter Topology CategoryTheory AlgebraicGeometry DeligneKummer

set_option autoImplicit false

noncomputable section

/-!
## Point identifications in the algebraic family
-/

section d34labels

open scoped Classical
variable {B:Type}[CommRing B]{n m:ℕ}{P:Poles B n}(M:Marks P m)
  {ι:Type}(p:Fin (m+1)→ι)

open scoped Schemes AlgebraicGeometry AffineRings
open Schemes (affine specMap along Character)
open MarkedScheme (Pt atPt base coord model)
variable [Algebra ℂ B]

variable (x y:Pt P.Ring)
abbrev Mark (i:Fin (m+1)):=coord P x=(model M).b (base P x) i
abbrev record (u:Ring M p):=atPt (along (normalize M p) x) u

theorem record_eq (u:Ring M p) : record M p x u=atPt x u.val := by
  rw [record,MarkedScheme.along];rfl

theorem hits : atPt x (MarkedScheme.polynomial M)=0 ↔ ∃i,Mark M x i:=by
  rw [MarkedScheme.polynomial,map_prod,Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ,true_and,map_sub,sub_eq_zero,←MarkedScheme.project]
  rfl

theorem marked {i:Fin (m+1)}(hi:Mark M x i)(v:P.Ring) :
    atPt x v=atPt (base P x) (M.eval v i) := by
  let z:=along (MarkedScheme.inclusion M) (MarkedScheme.sectionPoint (base P x) i)
  have h:z=x:=MarkedScheme.unique P (by
    apply (Schemes.affineHomeo B).symm.injective
    apply AlgHom.ext
    intro a
    change atPt (base P z) a=atPt (base P x) a
    rw [MarkedScheme.project,MarkedScheme.mark_at,AlgHom.commutes];rfl) (by
    change atPt z P.t=_
    rw [MarkedScheme.mark_at,MarkedScheme.marked];exact hi.symm)
  exact (congrArg (fun r=>atPt r v) h.symm).trans (MarkedScheme.mark_at _ _ _ _)

theorem name_eq {i:Fin (m+1)}(hi:Mark M x i)(f:ι→B) :
    record M p x (named M p f)=atPt (base P x) (f (p i)) := by
  rw [record_eq,marked _ _ hi,evaluate]

theorem label_eq {i j:Fin (m+1)} (h:base P x=base P y)(hi:Mark M x i)(hj:Mark M y j) :
    along (normalize M p) x=along (normalize M p) y ↔ p i=p j := by
  constructor
  · intro e
    by_contra g
    let f:=fun a:ι=>if a=p j then (0:B) else 1
    have he:record M p x (named M p f)=record M p y (named M p f):=congrArg (fun z=>atPt z _) e
    rw [name_eq _ _ _ hi,name_eq _ _ _ hj] at he
    simp [f,g] at he
  intro g
  apply (Schemes.affineHomeo _).symm.injective
  apply AlgHom.ext
  intro u
  change record M p x u=record M p y u
  rw [record_eq,record_eq,marked _ _ hi,marked _ _ hj,h,(mem _ _ _).mp u.2 _ _ g]

theorem multiply (v:P.Ring) : record M p x (multiple M p v)=atPt x (MarkedScheme.polynomial M)*atPt x v:=by
  rw [record_eq];exact map_mul _ _ _

theorem same (h:base P x=base P y) :
    along (normalize M p) x=along (normalize M p) y ↔ x=y ∨ ∃i j,Mark M x i ∧ Mark M y j ∧ p i=p j:=by
  constructor
  · intro e
    have t (v:P.Ring) : atPt x (MarkedScheme.polynomial M)*atPt x v=atPt y (MarkedScheme.polynomial M)*atPt y v:=by
      rw [←multiply M p x,←multiply M p y,record,record,e]
    have eqn:atPt x (MarkedScheme.polynomial M)=atPt y (MarkedScheme.polynomial M):=by simpa using t 1
    by_cases hx:atPt x (MarkedScheme.polynomial M)=0
    · obtain ⟨i,hi⟩:=(hits M x).mp hx
      obtain ⟨j,hj⟩:=(hits M y).mp (eqn.symm.trans hx)
      exact .inr ⟨i,j,hi,hj,(label_eq M p x y h hi hj).mp e⟩
    exact .inl (MarkedScheme.unique P h (mul_left_cancel₀ hx (by rw [←eqn] at t;exact t P.t)))
  rintro (rfl|⟨i,j,hi,hj,hp⟩)
  · rfl
  exact (label_eq M p x y h hi hj).mpr hp

end d34labels

/-!
## Exact description of the closed relative locus, including the absolute case
-/

section d34picks

open scoped Classical
variable {B:Type}[CommRing B]{n m:ℕ}{P:Poles B n}(M:Marks P m)
  {ι:Type}(p:Fin (m+1)→ι)

open scoped Schemes AlgebraicGeometry AffineRings
open Schemes (affine specMap along Character)
open MarkedScheme (Pt atPt base coord model)
variable [Algebra ℂ B]
variable (s:Set ι)

theorem picks (x:Pt P.Ring) : along (normalize M p) x ∈ range (along (relative M p s)) ↔
    ∃j,Mark M x j ∧ p j∈s:=by
  have eqn:along (normalize M p) x=specMap (atPt (along (normalize M p) x)):=
    ((Schemes.affineHomeo _).apply_symm_apply _).symm
  rw [eqn]
  change specMap _∈DeligneModification.mark (Schemes.cut _) ↔ _
  rw [DeligneNormalization.cut_iff]
  constructor
  · intro h
    have he:record M p x (multiple M p 1)=0:=h (multiple_mem M p 1 s)
    rw [multiply,map_one,mul_one] at he
    obtain ⟨j,hj⟩:=(hits M x).mp he
    refine ⟨j,hj,?_⟩
    by_contra hn
    let f:=fun i:ι=>if i∈s then (0:B) else 1
    have hv : named M p f∈ideal M p s:=(selected M p s _).mpr fun i hi=>by rw [evaluate,show f (p i)=0 from ite_eq_left hi]
    have ht : record M p x (named M p f)=0:=h hv
    rw [name_eq _ _ _ hj,show f (p j)=1 from ite_eq_right hn,map_one] at ht
    exact one_ne_zero ht
  rintro ⟨j,hj,hs⟩ y hy
  change record M p x y=0
  rw [record_eq,marked _ _ hj,(selected _ _ _ _).mp hy j hs,map_zero]

variable [Smooth (affine B).hom]
def presentation : BoundaryCurves.Presentation M (projection M p) (relative M p s) where
  f:=normalize M p
  over_base:=project M p
  onto:=onto M p
  collision i j:=p i=p j
  marked i:=p i∈s
  same x y h:=by
    have he:=same M p x y h
    unfold Mark at he
    rw [←h] at he
    exact he
  picks:=picks M p s

abbrev cover:=(presentation M p s).cover
abbrev pair:=BoundaryCurves.pair M _ _ (cover M p s)
abbrev system:=BoundaryCurves.system M _ _ (cover M p s)
theorem admissible {d:ℤ}(D:PerversePeriods.Realization (pair M p s) d) :
    MixedFlags.Accepted (system M p s) D ∧ BoundaryMixed.Both (system M p s) D :=
  BoundaryCurves.admissible _ _ _ _ D

end d34picks

end
end SharpPeriods.BoundaryFamily
