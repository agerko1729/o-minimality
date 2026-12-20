module

public import PeriodMixedStrictness.Intersection

@[expose] public section

/-!
# Exhaustion and separation of the induced Hodge steps beyond the indicated range
-/

noncomputable section

open Set Function Module
open scoped Classical

namespace SharpPeriods.MixedStrictness

open CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison
open scoped AlgebraicGeometry Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)

open Hodge.Decomposition MixedComparison
variable {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth)
  (t : Graded D.identify B) (x : Schemes.Point S) (i : Fin l)

def level (n : ℕ) (a p : ℤ) := min (p-a).toNat (n+1)

theorem level_le (n : ℕ) (a p : ℤ) : level n a p ≤ n+1 := min_le_right _ _

theorem tail_first {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (E : Pure V n) : E.tail 0 = ⊤ := by
  simp [Pure.tail,E.spans]

theorem tail_last {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (E : Pure V n) : E.tail (n+1) = ⊥ := by
  exact bot_unique (iSup_le fun j => iSup_le fun h => (Nat.not_le_of_lt j.isLt h).elim)

theorem down (U : Op S) : Antitone (fun p => (B.G p).sections U) :=
  antitone_int_of_succ_le (fun p => B.decreases p U)

theorem down_fiber : Antitone (fun p => (B.G p).space D.identify x) :=
  antitone_int_of_succ_le (fun p => Part.le_space D.identify _ _ (B.decreases p) x)

include t

theorem initial : (B.H i 0).space D.identify x = (B.W i.succ).space D.identify x := by
  refine le_antisymm (Part.le_space D.identify _ _ (B.upper i 0 (Nat.zero_le _)) x) fun v hv => ?_
  apply (t.induced x i 0 (Nat.zero_le _) ⟨v,hv⟩).mpr
  rw [tail_first]
  exact Submodule.mem_top

theorem final_step : (B.H i (depth i+1)).space D.identify x = (B.W i.castSucc).space D.identify x := by
  ext v
  have e (h : v ∈ (B.W i.succ).space D.identify x) :
      v ∈ (B.H i (depth i+1)).space D.identify x ↔ v ∈ (B.W i.castSucc).space D.identify x := by
    have he := t.induced x i _ le_rfl ⟨v,h⟩
    rw [tail_last,Submodule.mem_bot,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at he
    exact he
  exact ⟨fun h => (e (Part.le_space D.identify _ _ (B.upper i _ le_rfl) x h)).mp h,
    fun h => (e (Part.le_space D.identify _ _ (B.increases i) x h)).mpr h⟩

omit t in
theorem equal_sections (X Y : Part D.M) (e : ∀ x, X.space D.identify x = Y.space D.identify x)
    (U : Op S) : X.sections U = Y.sections U := by
  ext v
  simp only [Part.sections,flag_iff D,e]

theorem all_steps (p : ℤ) :
    Induces D (B.W i.castSucc) (B.W i.succ) (B.G p) (B.H i (level (depth i) (B.shift i) p)) := by
  intro U
  have d := down D B U
  rcases le_total (B.shift i) p with h | h
  · rcases le_total p (B.shift i + depth i + 1) with v | v
    · rw [B.induced i _ (level_le _ _ _) U,show B.shift i + (level (depth i) (B.shift i) p : ℤ) = p by
          unfold level; omega]
    · rw [show level (depth i) (B.shift i) p = depth i+1 by unfold level; omega]
      refine le_antisymm ?_ ?_
      · rw [equal_sections D _ _ (fun x => final_step D B t x i) U]; exact le_sup_left
      rw [B.induced i _ le_rfl U]
      exact sup_le_sup_left (inf_le_inf_left _ (d (by omega))) _
  · rw [show level (depth i) (B.shift i) p = 0 by unfold level; omega]
    refine le_antisymm ?_ ?_
    · rw [B.induced i 0 (Nat.zero_le _) U,Nat.cast_zero,add_zero]
      exact sup_le_sup_left (inf_le_inf_left _ (d h)) _
    rw [equal_sections D _ _ (fun x => initial D B t x i) U]
    exact sup_le (B.increases i U) inf_le_left

end SharpPeriods.MixedStrictness
