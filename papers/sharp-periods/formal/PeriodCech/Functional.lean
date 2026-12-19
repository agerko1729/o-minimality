module

public import PeriodCech.Classes

@[expose] public section

/-!
# Descending a linear diagram value to ordinary relative homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

namespace Cover.Atlas

variable {X : Type} [TopologicalSpace X] {m : ℕ} {U : Cover X m} {A : Set X}
  {D : Diagram.System (shape m)} (T : U.Atlas A D) (k : ℕ)

def Linear (v : D.H k → ℂ) := ∃ L : D.cycles k →ₗ[ℂ] ℂ, ∀ z, L z = v (D.project k z)

def Matches (v : D.H k → ℂ) (L : H A k →ₗ[ℂ] ℂ) := ∀ c, L (T.equiv k c) = v c

/-- Descend a linear Čech pairing to ordinary relative homology. -/
theorem descends (v : D.H k → ℂ) (hv : Linear k v) : ∃! L, T.Matches k v L := by
  obtain ⟨G,hG⟩ := hv
  let f := v ∘ (T.equiv k).symm
  have he (z : D.cycles k) : f (T.compareCycle k z) = G z := by
    rw [← equiv_project]
    exact (congrArg v ((T.equiv k).symm_apply_apply _)).trans (hG z).symm
  let L : H A k →ₗ[ℂ] ℂ := {
    toFun := f
    map_add' := fun x y => by
      obtain ⟨u,rfl⟩ := T.surjective k x
      obtain ⟨w,rfl⟩ := T.surjective k y
      rw [← map_add,he,he,he,map_add]
    map_smul' := fun a x => by
      obtain ⟨u,rfl⟩ := T.surjective k x
      rw [← map_smul,he,he,map_smul]
      rfl }
  have hm : T.Matches k v L := fun c => congrArg v ((T.equiv k).symm_apply_apply c)
  refine ⟨L,hm,fun M hM => LinearMap.ext (fun x => ?_)⟩
  obtain ⟨c,rfl⟩ := (T.equiv k).surjective x
  exact (hM c).trans (hm c).symm

end Cover.Atlas
end SharpPeriods.Cech
