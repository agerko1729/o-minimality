module

public import PeriodBoundaryMaps.Theorem

@[expose] public section

/-!
# The relative monodromy axiom depends only on the integer filtration
-/

namespace SharpPeriods.BoundaryIndex

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## Recovering the two successive steps at every weight center
-/

section d64levels

open scoped Classical
open AdmissibleGraded (level inside rising)
open AdmissibleWeights (Chain)
open RelativeMonodromy (Relative)
variable {R V:Type}[CommRing R][AddCommGroup V][Module R V]{l n:ℕ}
  {N:Module.End R V}{W:Fin (l+1)→Submodule R V}{c:Fin l→ℤ}
  {U:Fin (n+1)→Submodule R V}{d:Fin n→ℤ}

variable (h:Monotone W)(t:StrictMono c)
include h t
theorem next (i:Fin l):level W c (c i)=W i.succ:=
  le_antisymm (iSup_le fun _=>iSup_le fun e=>h (Nat.succ_le_succ (t.le_iff_le.mp e))) (inside W c i _ le_rfl)

theorem prev (a:W 0=⊥)(i:Fin l):level W c (c i-1)=W i.castSucc:=by
  refine le_antisymm (iSup_le fun j=>iSup_le fun e=>h (show j < i from t.lt_iff_lt.mp (by omega))) ?_
  have b (u:Fin (l+1))(hu:u ≤ i.castSucc):W u≤level W c (c i-1):=by
    cases u using Fin.cases with
    | zero=>rw [a];exact bot_le
    | succ j=>exact inside W c j _ (by have:=t (show j < i from hu);omega)
  exact b _ le_rfl

omit h t
theorem unchanged (k:ℤ)(e:∀i,c i≠k):level W c k=level W c (k-1):=
  le_antisymm (iSup_le fun j=>iSup_le fun u=>inside W c j _ (by have:=e j;omega)) (rising _ _ (by omega))

theorem common (k:ℤ)(c:Fin l→ℤ):∃i:Fin (l+1),
    ∀(V:Type)[AddCommGroup V][Module R V](W:Fin (l+1)→Submodule R V),Monotone W→W 0=⊥→level W c k=W i:=by
  let d:=Finset.univ.filter fun j=>c j≤k
  by_cases o:d.Nonempty
  · let i:=d.max' o
    have e:c i≤k:=(Finset.mem_filter.mp (Finset.max'_mem d o)).2
    exact ⟨i.succ,fun _ _ _ W h _=>le_antisymm (iSup_le fun j=>iSup_le fun a=>
      h (Nat.succ_le_succ (Finset.le_max' d j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)))) (inside W c i k e)⟩
  refine ⟨0,fun _ _ _ _ _ a=>Eq.trans ?_ a.symm⟩
  exact bot_unique (iSup_le fun j=>iSup_le fun hj=>(o ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩).elim)

end d64levels

/-!
## The relative monodromy axiom depends only on the integer filtration
-/

section d64rel

open scoped Classical
open AdmissibleGraded (level inside rising)
open AdmissibleWeights (Chain)
open RelativeMonodromy (Relative)
variable {R V:Type}[CommRing R][AddCommGroup V][Module R V]{l n:ℕ}
  {N:Module.End R V}{W:Fin (l+1)→Submodule R V}{c:Fin l→ℤ}
  {U:Fin (n+1)→Submodule R V}{d:Fin n→ℤ}

structure Indexed (W:Fin (l+1)→Submodule R V)(c:Fin l→ℤ):Prop where
  first:W 0=⊥
  up:Monotone W
  strict:StrictMono c

variable (w:Indexed W c)(u:Indexed U d)(he:level W c=level U d)
include w u he
theorem replace (i:Fin l):W i.succ=W i.castSucc ∨
    ∃j:Fin n,c i=d j ∧ W i.succ=U j.succ ∧ W i.castSucc=U j.castSucc:=by
  have q:W i.succ=level U d (c i):=(next w.up w.strict i).symm.trans (congrFun he _)
  have t:W i.castSucc=level U d (c i-1):=(prev w.up w.strict w.first i).symm.trans (congrFun he _)
  by_cases h:∃j,d j=c i
  · obtain ⟨j,b⟩:=h
    rw [←b] at q t
    exact .inr ⟨j,b.symm,q.trans (next u.up u.strict j),t.trans (prev u.up u.strict u.first j)⟩
  exact .inl (q.trans ((unchanged _ (not_exists.mp h)).trans t.symm))

theorem align (i:Fin (l+1)):∃j:Fin (n+1),W i=U j:=by
  cases i using Fin.cases with
  | zero=>exact ⟨0,w.first.trans u.first.symm⟩
  | succ i=>
    obtain ⟨j,hj⟩:=common (R:=R) (c i) d
    exact ⟨j,(next w.up w.strict i).symm.trans ((congrFun he _).trans (hj V U u.up u.first))⟩

open RelativeMonodromy (upper lower)
theorem move {H:ℤ→Submodule R V}(h:Relative N U d H):Relative N W c H where
  monotone:=h.monotone
  first:=h.first
  last:=h.last
  move:=h.move
  stable i:=by
    obtain ⟨j,e⟩:=align w u he i
    rw [e]
    exact h.stable j
  injective i a v hv hx:=by
    rcases replace w u he i with t|⟨j,e,q,g⟩
    · exact Submodule.mem_sup_left (t ▸ hv.1)
    unfold upper at hv
    unfold lower at hx ⊢
    rw [q,e] at hv
    rw [g,e] at hx ⊢
    exact h.injective _ _ _ hv hx
  surjective i a v hv:=by
    rcases replace w u he i with t|⟨j,e,q,g⟩
    · refine ⟨0,Submodule.zero_mem _,?_⟩
      rw [map_zero,zero_sub]
      exact Submodule.mem_sup_left ((W i.castSucc).neg_mem (t ▸ hv.1))
    unfold upper at hv ⊢
    unfold lower
    rw [q,e] at hv
    rw [q,g,e]
    exact h.surjective _ _ _ hv

theorem relative (H:ℤ→Submodule R V):Relative N W c H ↔ Relative N U d H:=
  ⟨move u w he.symm,move w u he⟩

end d64rel

end
end SharpPeriods.BoundaryIndex
