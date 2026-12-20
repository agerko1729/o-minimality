module

public import PeriodRelativeBettiHyper.Fill
public import PeriodRelativeBettiSubmersion.Morphism

@[expose] public section

/-!
# Čech descent for adjacent matching schemes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Schemes Hypercover Function CategoryTheory
open scoped Schemes

variable {X Y A B : TopCat.{0}} (R : Y → X → Prop) (S : A → B → Prop)
    (u : Y ≃ₜ A) (v : X ≃ₜ B) (h : ∀ y x, R y x ↔ S (u y) (v x))

def moveTuple (n : ℕ) : Tuple R n ≃ₜ Tuple S n :=
  (u.prodCongr (Homeomorph.piCongrRight fun _ : Fin n => v)).subtype
    (fun z => forall_congr' fun i => h z.1 (z.2 i))

include h in
theorem moveNerve : (nerve R).Exact ↔ (nerve S).Exact :=
  Object.move (moveTuple R S u v h) (fun _ _ _ => rfl)

namespace Coskeleton

variable {N k : ℕ} (D : Truncated N) (hk : k+1 ≤ N) (n : ℕ)

abbrev graph : (TopCat.of (D.Match (prev hk) n)) → (TopCat.of (D.Match hk n)) → Prop :=
  fun x y => x = restrict D hk (Nat.le_succ k) y

variable (h : D.Bounded)

abbrev lo := h.shell (prev hk) n
abbrev hi := h.shell hk n

def transition : (hi D hk n h).base.obj ⟶ (lo D hk n h).base.obj :=
  (lo D hk n h).lift {
    get := fun hj f => (hi D hk n h).face.get (hj.trans (Nat.le_succ _)) f
    agree := fun hj hl f g => (hi D hk n h).face.agree (hj.trans (Nat.le_succ _)) (hl.trans (Nat.le_succ _)) f g }

theorem read_transition (x) : (lo D hk n h).homeo (along (transition D hk n h) x) =
    restrict D hk (Nat.le_succ k) ((hi D hk n h).homeo x) := by
  apply Subtype.ext
  funext i f
  have hi' := Nat.le_of_lt_succ i.2
  change (x ≫ transition D hk n h) ≫ (lo D hk n h).face.get hi' f = _
  rw [Category.assoc,transition,Truncated.Shell.read]
  rfl

theorem across (h : D.Bounded) (hc : D.Covers) : (nerve (graph D hk n)).Exact := by
  let f := transition D hk n h
  let g := (lo D hk n h).homeo
  let t := (hi D hk n h).homeo
  have he (x) : g (along f x) = restrict D hk (Nat.le_succ k) (t x) := read_transition D hk n h x
  have hf : Lifts (along f) := by
    have eq : along f = g.symm ∘ restrict D hk (Nat.le_succ k) ∘ t := funext fun x =>
      (g.symm_apply_apply _).symm.trans (congrArg g.symm (he x))
    rw [eq]
    exact (homeolifts g.symm).comp ((lifts D hk hc n).comp (homeolifts t))
  have hm (y x) : RealCharts.incidence f y x ↔ graph D hk n (g y) (t x) := by
    change y = along f x ↔ g y = _
    rw [← he,g.injective.eq_iff]
  exact (moveNerve _ _ g t hm).mp (cech f hf)

end Coskeleton

end SharpPeriods.Hyperdescent
