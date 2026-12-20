module

public import PeriodPureMeridian.Period

@[expose] public section

/-! # Evaluation on ordinary Betti cohomology -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureMeridian
open PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}

namespace Disk
variable (D:Disk X)

variable {W:Set X}(s:D.U⊆W) {u:V (Part W) 1}

include s in
theorem equal (k:raw W f=raw W g):D.read f=D.read g:=by
  have t (b):f (D.edge b)=g (D.edge b):=
    congrFun k (lift _ fun i=>s (D.mem b (D.inside b i)))
  change f (D.edge true)-f (D.edge false)=g (D.edge true)-g (D.edge false)
  rw [t true,t false]

include s in
theorem zero (h:Reads (raw W f) 0):D.read f=0:=by
  obtain ⟨a,k⟩:=(PureGerms.boundary h).mp rfl
  let p:=fun x:X=>if t:x∈W then a ⟨x,t⟩ else 0
  have t:raw W (delta p)=delta a:=by
    funext σ
    change p (atV σ 1).val-p (atV σ 0).val=_
    simp [p,delta]
  rw [D.equal s (k.trans t.symm)]
  exact D.trivial (fun _ _=>rfl)

include s in
theorem unique (h:Reads (raw W f) u)(k:Reads (raw W g) u):D.read f=D.read g:=by
  have a:=h.sub k
  rw [sub_self] at a
  have b:=D.zero s (f:=f-g) a
  rwa [map_sub,sub_eq_zero] at b

def representative (u:V (Part W) 1):Raw X 1:=up (exists_rep u).choose
theorem represents (u:V (Part W) 1):Reads (raw W (representative u)) u:=by
  rw [representative,raw_up];exact (exists_rep u).choose_spec

def period : V (Part W) 1 →ₗ[ℂ]ℂ where
  toFun u:=D.read (representative u)
  map_add' u v:=by
    rw [←map_add]
    exact D.unique s (represents _) ((represents u).add (represents v))
  map_smul' c u:=by
    change _=c • D.read _
    rw [←map_smul]
    exact D.unique s (represents _) ((represents u).smul c)

theorem apply (h:Reads (raw W f) u):D.period s u=D.read f:=D.unique s (represents _) h

theorem integral (h:u∈RelativeBetti.lattice (P (Part W)) 1):∃n:ℤ,(n:ℂ)=D.period s u:=by
  obtain ⟨v,k,t⟩:=exists_integral h
  rw [←raw_up v] at k t
  have b (j):∃n:ℤ,(n:ℂ)=up v (D.edge j):=t (lift _ fun x=>s (D.mem j (D.inside j x)))
  obtain ⟨m,hm⟩:=b true
  obtain ⟨n,hn⟩:=b false
  exact ⟨m-n,by rw [Int.cast_sub,hm,hn,apply _ _ k];rfl⟩

theorem real (u:V (Part W) 1):D.period s (conjugation (Part W) 1 u)=Star.star (D.period s u):=by
  have h:=represents u
  change D.period s (PureCup.action conj u)=_
  rw [apply D s h,apply D s (f:=post conj (representative u)) (h.post conj)]
  exact (star_sub ..).symm

theorem bijective :Function.Bijective (D.period Subset.rfl):=by
  refine ⟨(injective_iff_map_eq_zero _).mpr (fun u h=>?_),?_⟩
  · have p:=represents u
    obtain ⟨a,t⟩:=(D.classification (closed_iff.mpr p.closed)).mp h
    apply (PureGerms.boundary p).mpr
    exact ⟨a ∘ i _,funext fun σ=>t _ fun j=>(σ j).prop⟩
  obtain ⟨x,h⟩:=exists_class (closed_iff.mp D.closed)
  exact fun z=>⟨(z/unitPeriod) • x,by rw [map_smul,apply _ _ h,computes,smul_eq_mul,div_mul_cancel₀ _ unitPeriod_ne_zero]⟩

end Disk
end SharpPeriods.PureMeridian
