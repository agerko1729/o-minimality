module

public import PeriodCech.Layer

@[expose] public section

/-!
# Filling a total cycle with relative augmentation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

namespace Cover.Atlas

variable {X : Type} [TopologicalSpace X] {m k : ℕ} {U : Cover X m} {A : Set X}
  {D : Diagram.System (shape m)} (T : U.Atlas A D)

/-- Eliminate a total cycle with relative augmentation, beginning
with its largest simplex dimension. The filling has no first
column, so it can also correct a lift without changing its projection. -/
theorem eliminate (r : ℕ) (hr : r ≤ k+1) {z : D.Total} (hz : z ∈ D.cycles k)
    (ha : T.augment k (z k) ∈ supports (within A k)) (hu : ∀ n, r ≤ n → z n = 0) :
    ∃ y ∈ D.grade (k+1), D.diff y = z ∧ y (k+1) = 0 := by
  induction r generalizing z with
  | zero =>
    have he : z = 0 := funext (fun n => hu n (Nat.zero_le _))
    exact ⟨0,Submodule.zero_mem _,by rw [he,map_zero],rfl⟩
  | succ r ih =>
    have hh := congrFun (show D.diff z = 0 from hz.2) r
    simp only [D.diff_apply,hu (r+1) le_rfl,map_zero,zero_add,Pi.zero_apply] at hh
    have ht : T.augment r (z r) ∈ supports (within A r) := by
      by_cases h : r = k
      · subst r; exact ha
      rw [T.augment_homogeneous hz.1 h]
      exact Submodule.zero_mem _
    let x := place r (T.fillRow (z r))
    have hx : x ∈ D.grade (k+1) := place_grade (T.fill_homogeneous (hz.1 r))
    have hp (n : ℕ) (hn : r < n) : x n = 0 := place_ne _ (by omega)
    have hw (n : ℕ) (hn : r ≤ n) : (z-D.diff x) n = 0 := by
      rw [Pi.sub_apply,D.diff_apply,hp (n+1) (by omega),map_zero,zero_add]
      by_cases he : n = r
      · subst n
        rw [show x r = T.fillRow (z r) from place_eq _,T.horizontal_fill hh ht,sub_self]
      rw [hu n (by omega),hp n (by omega),map_zero,sub_self]
    have hv := (D.cycles k).sub_mem hz (D.complex T.cancel k ⟨x,hx,rfl⟩)
    have hg : T.augment k ((z - D.diff x) k) ∈ supports (within A k) := by
      rw [hw k (by omega),map_zero]
      exact Submodule.zero_mem _
    obtain ⟨y,hy,he,hf⟩ := ih (by omega) hv hg hw
    refine ⟨y+x,(D.grade _).add_mem hy hx,?_,?_⟩
    · rw [map_add,he,sub_add_cancel]
    rw [Pi.add_apply,hf,hp _ (by omega),add_zero]

theorem eliminate_all {z : D.Total} (hz : z ∈ D.cycles k)
    (ha : T.augment k (z k) ∈ supports (within A k)) :
    ∃ y ∈ D.grade (k+1), D.diff y = z ∧ y (k+1) = 0 :=
  T.eliminate (k+1) le_rfl hz ha (fun _ h => above_grade hz.1 h)

end Cover.Atlas
end SharpPeriods.Cech
