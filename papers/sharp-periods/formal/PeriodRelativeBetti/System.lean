module

public import PeriodRelativeBetti.Rule
public import PeriodHodgeSystem.Variation

@[expose] public section

/-!
# The integral local system on the base of a topologically locally trivial pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open scoped Topology Classical
open CategoryTheory Set Filter Cycles.Transport

namespace Family

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)
  (hb : F.Trivializes) (hS : Joins S)

include hb hS

theorem system : (F.rule k).System where
  near h := F.near k h
  unique {x s t} hs ht he := by
    obtain ⟨U,P,hU,hP⟩ := hb x
    have hx := mem_of_mem_nhds hU
    have ha := (F.flat_iff k P hx hS hU hP s).mp hs
    have hd := (F.flat_iff k P hx hS hU hP t).mp ht
    rw [he] at ha
    exact (ha.and hd).mono fun _ h => h.1.trans h.2.symm
  onto x v := by
    obtain ⟨U,P,hU,_⟩ := hb x
    have hx := mem_of_mem_nhds hU
    let a := backward k (F.chart P hx) v
    refine ⟨_,F.spread_germ k P hU a,?_⟩
    rw [F.spread_at k P hx]
    exact LinearEquiv.symm_apply_apply _ _

theorem parallel : Hodge.Parallel (F.germs k) (fun s v => v ∈ lattice (F.pair s) k) := by
  intro x s hs
  obtain ⟨U,P,hU,hP⟩ := hb x
  have hx := mem_of_mem_nhds hU
  filter_upwards [hU,(F.flat_iff k P hx hS hU hP s).mp hs] with y hy he
  rw [← lattice_iff k (F.chart P hy),he,F.spread_at k P hy,LinearEquiv.apply_symm_apply,lattice_iff]

def latticeSystem (hfin : F.IntegralFinite k) : Hodge.LatticeSystem (F.rule k).atPoint where
  carrier s := lattice (F.pair s) k
  full s := letI := hfin s;full _ _
  parallel := F.parallel k hb hS

omit hb hS in
def evaluation (hfin : F.IntegralFinite k) (s : S) : F.hom k s ≃ₗ[ℂ] Module.Dual ℂ (F.V k s) :=
  letI := hfin s
  letI := finite (F.pair s) k
  cycles _ _

end Family

end SharpPeriods.RelativeBetti
