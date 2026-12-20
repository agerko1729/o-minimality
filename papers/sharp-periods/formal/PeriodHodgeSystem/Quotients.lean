module

public import PeriodHodge.Weights

@[expose] public section

/-!
# Constant lifts of bases of the weight quotients
-/

noncomputable section

open Set Filter Matrix Module SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Hodge

abbrev Vec (r : ℕ) := Fin r → ℂ

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {r l : ℕ}

/-- The columns project to a basis of the quotient of `high` by
`low`. They need not span an invariant complement. -/
structure Adapted {d : ℕ} (low high : Submodule ℂ V) (s : Vec d →ₗ[ℂ] V) : Prop where
  mem : ∀ a, s a ∈ high
  independent : ∀ a, s a ∈ low → a = 0
  spans : ∀ v ∈ high, ∃ a, v - s a ∈ low

namespace Weights

variable (W : Weights r l)

/-- Coordinates on the genuine submodule quotient. -/
def fromChain (U : Fin (l+1) → Submodule ℂ (Vec r)) (h₀ : U 0 = ⊥)
    (h₁ : U (Fin.last l) = ⊤) (hm : Monotone U) : Weights r l := by
  let B := fun i : Fin l => (U i.castSucc).comap (U i.succ).subtype
  let e := fun i : Fin l => (Module.finBasis ℂ (U i.succ ⧸ B i)).equivFun
  exact {
    sub := U
    first := h₀
    last := h₁
    increasing := hm
    dim := fun i => finrank ℂ (U i.succ ⧸ B i)
    proj := fun i => (e i).toLinearMap.comp (B i).mkQ
    onto := fun i => (e i).surjective.comp (B i).mkQ_surjective
    kernel := fun i v => by
      change e i ((B i).mkQ v) = 0 ↔ _
      rw [map_eq_zero_iff _ (e i).injective]
      exact Submodule.Quotient.mk_eq_zero (B i) }

def lift (i : Fin l) : Vec (W.dim i) →ₗ[ℂ] W.sub i.succ :=
  ((W.proj i).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (W.onto i))).choose

theorem proj_lift (i : Fin l) (a : Vec (W.dim i)) : W.proj i (W.lift i a) = a :=
  LinearMap.congr_fun
    ((W.proj i).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (W.onto i))).choose_spec a

def columns (i : Fin l) := (W.sub i.succ).subtype.comp (W.lift i)

theorem residue (i : Fin l) (v : W.sub i.succ) : v.val - W.columns i (W.proj i v) ∈ W.sub i.castSucc := by
  apply (W.kernel i (v - W.lift i (W.proj i v))).mp
  rw [map_sub, W.proj_lift, sub_self]

theorem adapted (i : Fin l) : Adapted (W.sub i.castSucc) (W.sub i.succ) (W.columns i) where
  mem a := (W.lift i a).property
  independent a h := (W.proj_lift i a).symm.trans ((W.kernel i _).mpr h)
  spans v h := ⟨_, W.residue i ⟨v, h⟩⟩

def restrict {M : Mat r} (h : W.Preserves M) (i : Fin l) :
    W.sub i.succ →ₗ[ℂ] W.sub i.succ := (endo M).restrict (h i.succ)

/-- The action on the quotient is independent of the lifts. -/
def action {M : Mat r} (h : W.Preserves M) : W.Action M where
  stable := h
  graded i := LinearMap.toMatrix' ((W.proj i).comp ((W.restrict h i).comp (W.lift i)))
  compatible i v := by
    rw [LinearMap.toMatrix'_mulVec]
    change W.proj i (W.restrict h i v) = W.proj i (W.restrict h i (W.lift i (W.proj i v)))
    rw [← sub_eq_zero, ← map_sub, ← map_sub, W.kernel]
    exact h _ _ (W.residue i v)

theorem mod_weight {M : Mat r} (A : W.Action M) (i : Fin l) (v : Vec (W.dim i)) :
    M *ᵥ W.columns i v - W.columns i (A.graded i *ᵥ v) ∈ W.sub i.castSucc := by
  have h := W.residue i ⟨M *ᵥ (W.lift i v).val, A.stable i.succ _ (W.lift i v).property⟩
  rw [A.compatible i (W.lift i v), W.proj_lift] at h
  exact h

end Weights

end SharpPeriods.Hodge
