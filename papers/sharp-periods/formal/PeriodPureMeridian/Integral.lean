module

public import PeriodPureMeridian.Betti

@[expose] public section

/-! # Integrality of singular one-cocycles from local integrality -/

noncomputable section
open Set CategoryTheory Filter
open scoped Classical Topology
namespace SharpPeriods.PureMeridian
open PureGerms Cycles.Chains Cycles.Transport PureCup PureDisk PureLocal
variable {X Y:TopCat.{0}} {I:Type} {U:Set X} {f g:Raw X 1} {a b:X→ℂ}

def IntVal (z:ℂ):=∃a:ℤ,(a:ℂ)=z

theorem IntVal.sub {a b:ℂ}(u:IntVal a)(v:IntVal b):IntVal (a-b):=by
  obtain ⟨m,rfl⟩:=u
  obtain ⟨n,rfl⟩:=v
  exact ⟨m-n,Int.cast_sub ..⟩

theorem refine_edge (σ:Simp X 1):∃u v,refineChain X 1 (atom σ)=atom u-atom v:=by
  rw [refineChain,action_atom,mesh,mesh,sides_id,fundamental,boundary_atom,Fin.sum_univ_two]
  simp only [sign,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul,←sub_eq_add_neg,
    map_sub,coning_atom,mapping_atom]
  exact ⟨_,_,rfl⟩

theorem repeated_integral (h:Integral f)(k:ℕ)(σ:Simp X 1):IntVal (extend f (repeated X 1 k (atom σ))):=by
  induction k generalizing σ with
  | zero=>rw [repeated_zero,extend_atom];exact h σ
  | succ k ih=>
    obtain ⟨u,v,e⟩:=refine_edge σ
    rw [repeated,pow_succ,Module.End.mul_apply,e,map_sub,map_sub]
    exact (ih u).sub (ih v)

theorem integral_of_local (h:diff f=0)(t:∀x:X,∃U∈𝓝 x,∀σ∈within U 1,IntVal (f σ)):Integral f:=by
  choose U u e using t
  let B:Cover X X:=⟨fun i=>interior (U i),fun _=>isOpen_interior,fun x=>⟨x,mem_interior_iff_mem_nhds.mpr (u x)⟩⟩
  let g:Raw X 1:=fun σ=>if IntVal (f σ) then f σ else 0
  have p:Integral g:=by
    intro σ
    dsimp [g]
    split
    next v=>exact v
    exact ⟨0,Int.cast_zero⟩
  intro σ
  obtain ⟨k,hk⟩:=(B.small_atom σ).exists
  have l:extend f (repeated X 1 k (atom σ))=extend g (repeated X 1 k (atom σ)):=by
    refine supported_ext ?_ hk
    intro w t'
    obtain ⟨i,j⟩:=inside B t'
    rw [extend_atom,extend_atom]
    exact (ite_eq_left (e i _ fun r=>interior_subset (j r))).symm
  rw [←extend_atom f,←stable_all h (atom σ) k,l]
  exact repeated_integral p k σ

end SharpPeriods.PureMeridian
