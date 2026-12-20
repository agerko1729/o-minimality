module

public import PeriodWeylLocalization.Derivative

@[expose] public section

/-!
# All classes have a common denominator and f acts invertibly
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylLocalization

open SpecializationCenter AlgebraicBundleGrowth AlgebraicBundleShear WeylExtension

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
variable (P : Weyl K n M)

open Finsupp (single)
open Tower (bracket)
open MvPolynomial
variable (f : Poly K n)

theorem monotone : Monotone (fun j => (stage P f j).range) := by
  apply monotone_nat_of_le_succ
  rintro j _ ⟨v,rfl⟩
  exact ⟨_,transition P f j v⟩

theorem fraction (w : Space P f) : ∃ j v, stage P f j v = w := by
  let W := ⨆ j, (stage P f j).range
  have e : W.mkQ = 0 := by
    apply ext_stage P f
    intro j v
    change stage P f j v ∈ W.mkQ.ker
    rw [Submodule.ker_mkQ]
    exact Submodule.mem_iSup_of_mem j ⟨v,rfl⟩
  have hw : w ∈ W := by rw [← W.ker_mkQ,e,LinearMap.ker_zero]; exact Submodule.mem_top
  exact (Submodule.mem_iSup_of_directed _ (monotone P f).directed_le).mp hw

theorem invertible : Bijective (pos (localized P f) f) := by
  obtain ⟨b,hb,_⟩ := colimit P f (fun j => stage P f (j+1)) (fun j v => transition P f (j+1) v)
  have he : LeftInverse b (pos (localized P f) f) := by
    intro w
    obtain ⟨j,v,rfl⟩ := fraction P f w
    rw [stage_pos,hb,transition]
  refine ⟨he.injective,fun w => ?_⟩
  obtain ⟨j,v,rfl⟩ := fraction P f w
  exact ⟨_,lowers P f j v⟩

theorem clears (w : Space P f) : ∃ k v, (pos (localized P f) f ^ k) w = canonical P f v := by
  obtain ⟨j,v,rfl⟩ := fraction P f w
  exact ⟨_,_,denominator P f j v⟩

end SharpPeriods.WeylLocalization
