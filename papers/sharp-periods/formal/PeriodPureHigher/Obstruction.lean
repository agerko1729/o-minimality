module

public import PeriodPureHigher.Disk

@[expose] public section

/-! # A nonzero compact two-class killed by puncturing -/

noncomputable section
open CategoryTheory Set Filter
open scoped Classical Topology
namespace SharpPeriods.PureHigher
open PureCup PureGerms PureDisk PureSurface PureMeridian Cycles.Chains Cycles.Transport
variable {X Y:TopCat.{0}} {I:Type} {n:ℕ} (B:Cover X I) {f g:Raw X (n+1)}

open PureMarks
variable {A:Atlas X}{M:Finset X}(S:System A M){x:X}(j:x∈M)

variable (A) [CompactSpace X][T2Space X](x:X)

include A in
theorem obstruction:∃v:V X 2,v≠0 ∧ cut (W {x}) 2 v=0:=by
  let s:=(select A {x}).some
  let D:=s.d x
  let T:=W {x}
  let b:=D.differential
  have e:T ∩ D.full=D.U:=joint s (Finset.mem_singleton_self _)
  have l:T ∪ D.full=univ:=by
    rw [show T∪ D.full=W (Finset.erase {x} x) from union s,Finset.erase_singleton];simp [W]
  have o:EqIn (T∩D.full) (diff b) 0:=by rw [e];exact D.closed
  obtain ⟨g,h,j,k⟩:=patch_closed (opens _) D.c.open_target (fun σ _=>congrFun (derivative b) σ)
    (fun σ _=>congrFun (PureCup.zero (X:=X) (n:=2)).closed σ) o
  have q:diff g=0:=by rw [l] at h;exact funext fun σ=>h σ (fun _=>mem_univ _)
  obtain ⟨v,t⟩:=exists_class q
  refine ⟨v,?_,PureCup.unique (PureGerms.read (i _) t) (exact_reads.mp ⟨b,fun σ a=>(j σ a).symm⟩)⟩
  intro n
  rw [n] at t
  obtain ⟨p,r⟩:=(exact_iff g).mp t
  have z:In D.full p:=by intro σ hs;rw [r];exact k σ hs
  obtain ⟨a,ha⟩:=PureDisk.primitive (by rw [D.source];exact convex_ball _ _) D.src z
  have d:D.read p=0:=D.trivial (fun σ a'=>ha σ (fun i'=>(a' i').1))
  have m:In T (p-b):=by intro σ hs;rw [sub,Pi.sub_apply,r,j _ hs,sub_self]
  obtain ⟨u,w⟩:=exists_class (In.iff.mp m)
  let y:↥({x}:Finset X):=⟨x,by simp⟩
  have v':s.periods u y=0:=by
    have b':=PureResidues.total s u
    rw [Finset.sum_eq_single y (fun a _ h=>by
      exact (h (Subtype.ext (Finset.mem_singleton.mp a.prop))).elim) (fun h=>(h (Finset.mem_univ y)).elim)] at b'
    exact b'
  rw [s.eval w] at v'
  change D.read (p-D.differential)=0 at v'
  rw [map_sub,d,D.computes,zero_sub,neg_eq_zero] at v'
  exact Disk.unitPeriod_ne_zero v'

end SharpPeriods.PureHigher
end

noncomputable section
open CategoryTheory Set Filter
open scoped Classical Topology
namespace SharpPeriods.PureHigher
open PureCup PureGerms PureDisk PureSurface PureMeridian Cycles.Chains Cycles.Transport
variable {X Y:TopCat.{0}} {I:Type} {n:ℕ} (B:Cover X I) {f g:Raw X (n+1)}

open PureMarks
variable {A:Atlas X}{M:Finset X}(S:System A M){x:X}(j:x∈M)

variable (A M) [CompactSpace X][T2Space X] [Module.Finite ℂ (V X 2)]

include A in
theorem vanishing (h:Module.finrank ℂ (V X 2)=1)(m:M.Nonempty):Subsingleton (V (Space M) 2):=by
  obtain ⟨x,hx⟩:=m
  obtain ⟨v,v',t⟩:=obstruction A x
  let i':=cut (W M) 2
  have k: v∈i'.ker:=by
    obtain ⟨f,g⟩:=exists_rep v
    have s:Reads (raw (W {x}) f) (cut (W {x}) 2 v):=PureGerms.read (i _) g
    rw [t] at s
    obtain ⟨w,d⟩:=exact_reads.mpr s
    have q:Exact (W M) f:=⟨w,fun σ b=>d σ (fun a c=>b a (Finset.mem_singleton.mp c ▸ hx))⟩
    exact PureCup.unique (PureGerms.read (i (W M)) g) (exact_reads.mp q)
  have p:i'.ker=⊤:=Submodule.eq_top_of_finrank_eq (by
    have l:=Submodule.finrank_le i'.ker
    have j:Module.finrank ℂ i'.ker ≠0:=fun e=>v' ((Submodule.finrank_eq_zero.mp e).le k)
    omega)
  have b (u:V (Space M) 2):u=0:=by
    obtain ⟨w,rfl⟩:=surj A M 0 u
    exact p.ge Submodule.mem_top
  exact ⟨fun x y=>(b x).trans (b y).symm⟩

end SharpPeriods.PureHigher
