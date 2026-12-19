module

public import PeriodKoszul.Clearing
public import PeriodKoszul.UnitIdeal

@[expose] public section

/-!
# Čech acyclicity for a principal cover of an affine thickening
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Koszul

open scoped BigOperators

open Finset Finset

variable {ι R M : Type*} [LinearOrder ι] [Fintype ι] [CommRing R] [AddCommGroup M]
  [Module R M] (p : ι → R) (I : Ideal R)

theorem thickening (h : Ideal.span (Set.range p) ⊔ I = ⊤)
    (b : ℕ) (ann : ∀ c ∈ I ^ b, ∀ w : M, c • w = 0) :
    (boundary M p).ker = (boundary M p).range := by
  refine le_antisymm ?_ ?_
  · intro v hv
    obtain ⟨k,x,hx,hd⟩ := lift_cycle p hv
    obtain ⟨t,ht⟩ := partition p I h k b
    have he (S : Finset ι) : (∑ i, t i * p i ^ k) • x S = x S := by
      have hh := ann _ ht (x S)
      rw [sub_smul,one_smul,sub_eq_zero] at hh
      exact hh.symm
    refine ⟨decode M p k (∑ i, t i • down R M i x),?_⟩
    rw [decode_commutes,differential,contract (fun i => p i ^ k) t x he hd,hx]
  · rintro _ ⟨w,rfl⟩
    exact boundary_square p w

theorem affine (h : Ideal.span (Set.range p) = ⊤) :
    (boundary M p).ker = (boundary M p).range :=
  thickening p ⊥ (by rw [sup_bot_eq,h]) 1 fun c hc w => by
    have hc' : c = 0 := by simpa only [pow_one,Submodule.mem_bot] using hc
    rw [hc',zero_smul]

end SharpPeriods.Koszul
