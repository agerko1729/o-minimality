module

public import PeriodHypercover.Cells
public import PeriodHypercover.Naturality

@[expose] public section

/-!
# The simplicial identities after freely attaching cells
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace

namespace Truncated.Boundary

variable {N k : ℕ} {D : Truncated N} {hk : k ≤ N} {A : Space}
  (F : D.Boundary hk (k+1) A)
variable {m n : ℕ}


def next : Truncated N where
  X := enlarge D k A
  map := F.arrow
  id' hn := by
    apply Attach.ext
    · rw [Category.comp_id,F.previous_arrow,D.id',Category.id_comp]
    · intro u
      rw [Category.comp_id,F.enter_arrow,OrderHom.comp_id,F.action_onto]
  comp' hl hm hn f g := by
    apply Attach.ext
    · rw [← Category.assoc,F.previous_arrow,F.previous_arrow,Category.assoc,
        F.previous_arrow,D.comp' hl hm,Category.assoc]
    · intro u
      rw [← Category.assoc,F.enter_arrow,F.enter_arrow,F.action_arrow,OrderHom.comp_assoc]

def incl : Hom D F.next where
  app j _ := previous D k A j
  natural hm hn u := (F.previous_arrow hm hn u).symm

theorem unchanged : F.incl.Unchanged k := by
  intro j hj he
  have : IsEmpty (EpiIndex j k) := ⟨fun u => small he u.val u.2⟩
  exact inferInstanceAs (IsIso (Attach.old (D.X j) A (EpiIndex j k)))

theorem fills (hn : k+1 ≤ N) (h : Lifts F.realize) : Lifts (F.next.faces hk hn) := by
  let i : A ⟶ F.next.X (k+1) := F.action hn OrderHom.id
  have eq : F.incl.toMatch ∘ F.realize = F.next.faces hk hn ∘ along i := by
    funext p
    apply Subtype.ext
    funext j u
    have hj := Nat.le_of_lt_succ j.isLt
    change (p ≫ F.get hj u) ≫ previous D k A _ =
      (p ≫ F.action hn OrderHom.id) ≫ F.arrow (hj.trans hk) hn u
    rw [Category.assoc,Category.assoc,F.action_arrow,OrderHom.id_comp,F.action_small hj]
  exact Lifts.of_comp (eq ▸ (F.incl.liftMatch F.unchanged).comp h) (continuous_along _)

theorem retains {l} (hl : l ≤ k) (hn : n ≤ N) (h : Lifts (D.faces (hl.trans hk) hn)) :
    Lifts (F.next.faces (hl.trans hk) hn) :=
  F.incl.inherit (fun j hj e => F.unchanged j hj (e.trans hl)) (hl.trans hk) hn h

end Truncated.Boundary

end SharpPeriods.Hypercover
