module

public import PeriodRationalHodge

@[expose] public section

/-!
# Opposition of the shifted tails of a pure Hodge decomposition
-/

noncomputable section

open Set Function Module
open scoped Classical

namespace SharpPeriods.MixedStrictness

open Hodge.Decomposition
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (D : Pure V n)

def head (j : ℕ) := ⨆ (i : Fin (n+1)) (_ : i.val < j), D.H i

theorem pure_sum (j : ℕ) : D.tail j ⊔ head D j = ⊤ := by
  apply top_unique
  rw [← D.spans]
  refine iSup_le fun i => ?_
  rcases le_or_gt j i.val with e | e
  · exact (le_iSup₂ (f := fun i (_ : j ≤ i.val) => D.H i) i e).trans le_sup_left
  exact (le_iSup₂ (f := fun i (_ : i.val < j) => D.H i) i e).trans le_sup_right

theorem pure_disjoint (j : ℕ) : Disjoint (D.tail j) (head D j) := by
  have h : head D j ≤ (D.mask j).ker.map D.sum := by
    refine iSup_le fun i => iSup_le fun hi x hx => ?_
    let b : D.Parts := Pi.single i ⟨x,hx⟩
    have hb : D.mask j b = 0 := by
      funext k
      by_cases e : k = i
      · subst k; simp [Pure.mask_at,hi.not_ge]
      · simp [Pure.mask_at,b,e]
    exact ⟨b,hb,D.single _ _⟩
  refine Submodule.disjoint_def.mpr fun a ha hb => ?_
  obtain ⟨b,he,rfl⟩ := h hb
  rw [← (D.fixed j b).mpr ha,LinearMap.mem_ker.mp he,map_zero]

variable (H : HodgeStructure V n)

theorem reverse (j k : ℕ) (e : j+k = n+1) :
    (H.pure.tail k).comap H.conjugate = head H.pure j := by
  have h (i : Fin (n+1)) : i.val < j ↔ k ≤ i.rev.val := by
    change i.val < j ↔ k ≤ n + 1 - (i.val + 1)
    omega
  refine le_antisymm ?_ ?_
  · have ht : H.pure.tail k ≤ (head H.pure j).comap H.conjugate := by
      refine iSup_le fun i => iSup_le fun hi v hv => ?_
      have he : i.rev.val < j := (h i.rev).mpr (by simpa using hi)
      have sub : H.pure.H i.rev ≤ head H.pure j := le_iSup₂ (f := fun i (_ : i.val < j) => H.pure.H i) i.rev he
      exact sub (H.conjugation i v hv)
    intro v hv
    rw [← H.invol v]
    exact ht hv
  refine iSup_le fun i => iSup_le fun hi v hv => ?_
  have sub : H.pure.H i.rev ≤ H.pure.tail k := le_iSup₂ (f := fun i (_ : k ≤ i.val) => H.pure.H i) i.rev ((h i).mp hi)
  exact sub (H.conjugation i v hv)

theorem opposed (j k : ℕ) (e : j+k = n+1) :
    IsCompl (H.pure.tail j) ((H.pure.tail k).comap H.conjugate) := by
  rw [reverse H _ _ e]
  exact ⟨pure_disjoint H.pure j,codisjoint_iff.mpr (pure_sum H.pure j)⟩

end SharpPeriods.MixedStrictness
