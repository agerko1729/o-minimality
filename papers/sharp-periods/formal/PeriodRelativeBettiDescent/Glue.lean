module

public import PeriodRelativeBettiDescent.Small

@[expose] public section

/-!
# Excision for invariant integral homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Descent

open scoped BigOperators

open Set Cycles IntegralChains
open scoped Classical

variable {X : Type} [TopologicalSpace X] {U W V : Set X} {n : ℕ}

theorem seam (h : Acyclic (U ∩ W) V) {a b : Chain X n}
    (ha : a ∈ L U n) (hb : b ∈ L W n) (hd : down X n (a+b) ∈ L V n.pred) :
    ∃ r ∈ L (U ∩ W) n, down X n (a-r) ∈ L V n.pred := by
  cases n with
  | zero => exact ⟨0,(L _ _).zero_mem,(L _ _).zero_mem⟩
  | succ n =>
    change boundary X n (a+b) ∈ L V n at hd
    let d := boundary X n
    have hf : d a ∈ L W n ⊔ L V n := Submodule.mem_sup.mpr
      ⟨-d b,(L W n).neg_mem (in_bdry hb),d (a+b),hd,by rw [map_add];abel⟩
    obtain ⟨v,hv,w,hw,e⟩ := Submodule.mem_sup.mp (meet_sup (in_bdry ha) hf)
    have he : v = d a - w := eq_sub_of_add_eq e
    have hw' := mono inter_subset_right hw
    have h' : down X n v ∈ L V n.pred := by
      rw [he,map_sub,show down X n (d a) = 0 from boundary_closed a,zero_sub]
      exact (L _ _).neg_mem (in_down hw')
    obtain ⟨r,hr,he'⟩ := h n v hv h'
    refine ⟨r,hr,?_⟩
    change d (a-r) ∈ L V n
    rw [map_sub,← e,show v + w - d r = v - d r + w by abel]
    exact (L _ _).add_mem he' hw'

theorem pieces (hU : Acyclic U V) (hW : Acyclic W V) (h : Acyclic (U ∩ W) V)
    {a b : Chain X n} (ha : a ∈ L U n) (hb : b ∈ L W n) (hd : down X n (a+b) ∈ L V n.pred) :
    Reduces (U ∪ W) V (a+b) 0 := by
  obtain ⟨r,hr,he⟩ := seam h ha hb hd
  have hh : down X n (b+r) ∈ L V n.pred := by
    rw [show b+r = (a+b) - (a-r) by abel,map_sub]
    exact (L _ _).sub_mem hd he
  obtain ⟨d,hd,h₁⟩ := hU n (a-r) ((L _ _).sub_mem ha (mono inter_subset_left hr)) he
  obtain ⟨e,he,h₂⟩ := hW n (b+r) ((L _ _).add_mem hb (mono inter_subset_right hr)) hh
  refine ⟨d+e,(L _ _).add_mem (mono subset_union_left hd) (mono subset_union_right he),?_⟩
  rw [sub_zero,map_add,show a+b-(boundary X n d+boundary X n e) =
    (a-r-boundary X n d)+(b+r-boundary X n e) by abel]
  exact (L _ _).add_mem h₁ h₂

theorem Acyclic.union (hU : Acyclic U V) (hW : Acyclic W V) (h : Acyclic (U ∩ W) V)
    (hu : OpenIn (U ∪ W) U) (hw : OpenIn (U ∪ W) W) : Acyclic (U ∪ W) V := by
  intro n c hc hd
  obtain ⟨a,ha,b,hb,hg,he⟩ := split U W hu hw hc hd
  simpa only [Reduces,sub_zero] using he.trans (pieces hU hW h ha hb hg)

end SharpPeriods.RelativeBetti.Descent
