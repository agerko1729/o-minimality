module

public import PeriodRelativeBettiLocal.Paths

@[expose] public section

/-!
# Flat Betti sections and their integral lattice
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Local

open scoped BigOperators

open scoped Topology Classical
open CategoryTheory Set Filter Cycles.Transport

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)
  (hb : Stable F) (hS : Joins S)

include hb hS

theorem system : (F.rule k).System where
  near h := F.near k h
  unique {x s t} hs ht he := by
    obtain ⟨U,hU,hu⟩ := hs
    obtain ⟨V,hV,hv⟩ := ht
    filter_upwards [hS x _ (inter_mem hU hV)] with y hy
    obtain ⟨γ,hγ⟩ := hy
    refine LinearMap.ext fun b => ?_
    obtain ⟨a,ha⟩ := returns F k γ hb b
    exact (hu γ (fun i => (hγ i).1) _ _ ha).symm.trans
      ((congrArg (fun v : F.V k x => v a) he).trans (hv γ (fun i => (hγ i).2) _ _ ha))
  onto x v := by
    rcases hb with h | h
    · exact (F.system k h hS).onto x v
    obtain ⟨U,hx,_,hu⟩ := h.tubes x univ univ_mem
    obtain ⟨a,ha⟩ := (bijective_pull k _ (hu x hx k)).2 v
    exact ⟨F.trace k U a,⟨U,U.isOpen.mem_nhds hx,F.trace_flat k U a⟩,(F.trace_at k hx a).trans ha⟩

theorem parallel : Hodge.Parallel (F.germs k) (fun s v => v ∈ lattice (F.pair s) k) := by
  rcases hb with h | h
  · exact F.parallel k h hS
  intro x s hs
  obtain ⟨U,hx,_,hu⟩ := h.tubes x univ univ_mem
  obtain ⟨a,ha⟩ := (bijective_pull k _ (hu x hx k)).2 (s x)
  have ht : F.trace k U a ∈ F.germs k x := ⟨U,U.isOpen.mem_nhds hx,F.trace_flat k U a⟩
  have he := (system F k h.stable hS).unique hs ht ((F.trace_at k hx a).trans ha).symm
  filter_upwards [U.isOpen.mem_nhds hx,he] with y hy hh
  rw [hh,F.trace_at k hy,← ha,lattice_pull k _ (hu _ hy k),lattice_pull k _ (hu _ hx k)]

def latticeSystem (hf : F.IntegralFinite k) : Hodge.LatticeSystem (F.rule k).atPoint where
  carrier s := lattice (F.pair s) k
  full s := letI := hf s;full _ _
  parallel := parallel F k hb hS

end SharpPeriods.RelativeBetti.Local
