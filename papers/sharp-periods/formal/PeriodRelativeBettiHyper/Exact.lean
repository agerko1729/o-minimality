module

public import PeriodRelativeBettiHyper.Double

@[expose] public section

/-!
# Compact lifting hypercovers compute singular homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open CategoryTheory Schemes Hypercover
open scoped Schemes

namespace Coskeleton

variable {N k n : ℕ} (D : Truncated N) (hk : k+1 ≤ N) (a : ℕ)

theorem shared (x : Box D hk (a+1) n) (i : Fin (a+1)) : agree (x.1.2 i) (x.1.2 0) :=
  (x.2 i).symm.trans (x.2 0)

def paint (c : Fin n → Prop) : C(Box D hk (a+1) n,Box D hk (a+1) n) where
  toFun z := ⟨(z.1.1,fun i => color c (shared D hk a z i)),
    fun i => (z.2 i).trans (agree_color c (shared D hk a z i)).symm⟩
  continuous_toFun := by
    have he i : Continuous (fun z : Box D hk (a+1) n => z.1.2 i) := by fun_prop
    exact (continuous_subtype_val.fst.prodMk (continuous_pi (fun i =>
      continuous_color c _ _ (he i) (he 0) _))).subtype_mk _

def palette : (boxes D hk (a+1)).Palette (collapse D hk a) where
  paint := paint D hk a
  full _ x := Subtype.ext (Prod.ext rfl (funext fun i => full (shared D hk a x i)))
  empty _ x := Subtype.ext (Prod.ext rfl (funext fun i => empty (shared D hk a x i)))
  law _ _ _ := rfl

theorem contracted : (diagonal D hk a).map.Quasi :=
  Object.retract _ (first D hk a) (first_diagonal D hk a) (palette D hk a).track

theorem successor (h : D.Bounded) (hc : D.Covers) : (object D (prev hk)).Exact ↔ (object D hk).Exact := by
  let S := square D hk
  have e : (S.face 0 0).map.Quasi :=
    S.descent (columns D hk h hc) (diagonal D hk) (first_diagonal D hk 0) (fun _ _ _ _ => rfl) (contracted D hk)
  exact (rowZero D hk).symm.trans (e.across.symm.trans (rowOne D hk))

/-- Augmentation of the coskeleton is acyclic, in every degree.
Only matching maps in the truncated scheme diagram are used. -/
theorem acyclic (h : D.Bounded) (hc : D.Covers) {j : ℕ} (hj : j ≤ N) : (object D hj).Exact := by
  induction j with
  | zero => exact initial D
  | succ j ih => exact (successor D hj h hc).mp (ih (prev hj))

def Claims : Prop := ∀ {N : ℕ} (D : Truncated N), D.Bounded → D.Covers →
  ∀ {k : ℕ} (hk : k ≤ N), (object D hk).rows.augment.Quasi

theorem verified : Claims := fun D h hc _ hk => (object D hk).rows.quasi (acyclic D h hc hk)

end Coskeleton

end SharpPeriods.Hyperdescent
