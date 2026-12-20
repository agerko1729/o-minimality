module

public import PeriodPureHigher.Subdivision

@[expose] public section

/-! # Mayer–Vietoris primitives on an open union -/

noncomputable section
open CategoryTheory Set Filter
open scoped Classical Topology
namespace SharpPeriods.PureHigher
open PureCup PureGerms PureDisk PureSurface PureMeridian Cycles.Chains Cycles.Transport
variable {X Y:TopCat.{0}} {I:Type} {n:ℕ} (B:Cover X I) {f g:Raw X (n+1)}

variable {U T:Set X}(u:IsOpen U)(t:IsOpen T)

def cover:Cover (Part (U∪T)) Bool where
  opens b:=Subtype.val ⁻¹' (if b then U else T)
  isOpen b:=(by cases b;exact t;exact u : IsOpen (if b then U else T)).preimage continuous_subtype_val
  covers x:=x.prop.elim (fun p=>⟨true,p⟩) (fun p=>⟨false,p⟩)

theorem small {σ:Simp (Part (U∪T)) n}:σ∈(cover u t).small n ↔
    (i (U∪T)).comp σ∈within U n ∨ (i (U∪T)).comp σ∈within T n:=by
  constructor
  · intro m
    obtain ⟨b,j⟩:=inside _ m
    cases b
    · exact .inr j
    exact .inl j
  exact fun m=>.inl (m.elim (fun k=>⟨true,k⟩) (fun k=>⟨false,k⟩))

def patch (U:Set X)(f g:Raw X n):Raw X n:=fun σ=>if σ∈within U n then f σ else g σ

theorem agree {f g:Raw X n}(e:EqIn (U∩T) f g):EqIn U (patch U f g) f ∧ EqIn T (patch U f g) g:=
  ⟨fun _ h=>ite_eq_left h,fun σ h=>by
    unfold patch;split
    next k=>exact e _ fun x=>⟨k x,h x⟩
    rfl⟩

include u t in
theorem patch_closed (h:In U f)(j:In T g)(e:EqIn (U∩T) f g):
    ∃v,In (U∪T) v ∧ EqIn U v f ∧ EqIn T v g:=by
  obtain ⟨a,b⟩:=agree e
  have d:Closed (cover u t) (raw (U∪T) (patch U f g)):=by
    intro σ w
    rcases (small u t).mp w with o|o
    · exact (a.diff _ o).trans (h _ o)
    exact (b.diff _ o).trans (j _ o)
  obtain ⟨v,cv,v'⟩:=complete (cover u t) d
  have k (σ:Simp X (n+1)) (o:σ∈within U _ ∨ σ∈within T _):up v σ=patch U f g σ:=by
    have w:σ∈within (U∪T) _:=o.elim (fun k x=>Or.inl (k x)) (fun k x=>Or.inr (k x))
    rw [up,dite_eq_left w]
    exact v' (lift σ w) ((small u t).mpr o)
  exact ⟨up v,In.iff.mpr (by rw [raw_up,cv]),fun σ w=>(k σ (.inl w)).trans (a σ w),
    fun σ w=>(k σ (.inr w)).trans (b σ w)⟩

include u t in
theorem patch_exact {a b:Raw X n}(d:In (U∪T) f)
    (h:EqIn U (diff a) f)(j:EqIn T (diff b) f)(e:EqIn (U∩T) a b):Exact (U∪T) f:=by
  obtain ⟨r,s⟩:=agree e
  apply exact_reads.mpr
  let p:=raw (U∪T) (patch U a b)
  refine same (cover u t) (In.iff.mp d) (derivative p) ?_ ((exact_iff _).mpr ⟨p,rfl⟩)
  intro σ v;rcases (small u t).mp v with w|w
  · exact ((r.diff _ w).trans (h _ w)).symm
  exact ((s.diff _ w).trans (j _ w)).symm

end SharpPeriods.PureHigher
end

noncomputable section
open CategoryTheory Set Filter
open scoped Classical Topology
namespace SharpPeriods.PureHigher
open PureCup PureGerms PureDisk PureSurface PureMeridian Cycles.Chains Cycles.Transport
variable {X Y:TopCat.{0}} {I:Type} {n:ℕ} (B:Cover X I) {f g:Raw X (n+1)}

variable {U T:Set X}(u:IsOpen U)(t:IsOpen T)

theorem In.mono {f:Raw X n}(h:In U f)(l:T⊆U):In T f:=fun _ v=>h _ fun x=>l (v x)

theorem cone {c:Chart X}{a:ℂ}(hc:StarConvex ℝ a c.source)(h:In c.target f):Exact c.target f:=by
  refine ⟨fun σ=>f (turn c a σ),fun σ hσ=>?_⟩
  have t:=h (turn c a σ) (push_within c (PureMeridian.cone_in hc hσ))
  rw [diff,Fin.sum_univ_succ,PureMeridian.turn_zero hc hσ] at t
  simp only [sign_succ,neg_mul,Finset.sum_neg_distrib,PureMeridian.turn_succ hc hσ] at t
  rw [show sign (0:Fin (n+3))=1 from pow_zero _,one_mul,←sub_eq_add_neg,sub_eq_zero] at t
  exact t.symm

include u t in
theorem mayer {g:Raw X (n+2)}(h:In (U∪T) g)(a:Exact U g)(b:Exact T g)
    (p:∀f:Raw X (n+1),In (U∩T) f → Exact (U∩T) f):Exact (U∪T) g:=by
  obtain ⟨v,w⟩:=a
  obtain ⟨r,s⟩:=b
  obtain ⟨q,k⟩:=p (v-r) (by
    intro σ hσ;rw [sub,Pi.sub_apply,w _ (fun j=>(hσ j).1),s _ (fun j=>(hσ j).2),sub_self])
  exact patch_exact u t (a:=v-diff q) h (by rw [sub,derivative,sub_zero];exact w) s
    (fun σ t'=>by rw [Pi.sub_apply,k _ t',Pi.sub_apply,sub_sub_cancel])

include u t in
theorem extend_class (h:In U f)(d:Exact (U∩T) f):
    ∃a:Raw X (n+1),In (U∪T) a ∧ EqIn U a f:=by
  obtain ⟨r,k⟩:=d
  obtain ⟨a,j,p,_⟩:=patch_closed u t h (g:=diff r) (fun σ _=>congrFun (derivative _) σ) (fun σ k'=> (k σ k').symm)
  exact ⟨a,j,p⟩

end SharpPeriods.PureHigher
