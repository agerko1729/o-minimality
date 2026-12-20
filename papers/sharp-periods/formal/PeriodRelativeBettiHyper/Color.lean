module

public import PeriodRelativeBettiHyper.Fill

@[expose] public section

/-!
# Changing the last layer by a coherent choice of vertices
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Schemes Hypercover Function
open scoped Schemes Classical

namespace Coskeleton

variable {N k n i j : ℕ} {D : Truncated N} {hk : k+1 ≤ N} {x y : D.Match hk n}

abbrev agree (x y : D.Match hk n) := restrict D hk (Nat.le_succ k) x = restrict D hk (Nat.le_succ k) y

theorem small (h : agree x y) (hi : i ≤ k) (f : Arrow i n) :
    D.entry x.1 (hi.trans (Nat.le_succ k)) f = D.entry y.1 (hi.trans (Nat.le_succ k)) f :=
  congrArg (fun z => D.entry z.1 hi f) h

theorem missing (h : agree x y) (hi : i ≤ k+1) (hj : j ≤ k+1) (f : Arrow i j) (g : Arrow j n)
    (hf : ¬Surjective f) : D.entry x.1 hi (g.comp f) = D.entry y.1 hi (g.comp f) := by
  let F := Factor.make f
  have hh : F.j ≤ k := Nat.le_of_lt_succ ((F.lt hf).trans_le hj)
  have e : (g.comp F.b).comp F.a = g.comp f := congrArg g.comp F.eq'
  rw [← e,x.2 hi (hh.trans (Nat.le_succ k)),y.2 hi (hh.trans (Nat.le_succ k)),small h hh]

variable (c : Fin n → Prop)

def choice (x y : D.Match hk n) : D.Tuple (k+1) n :=
  fun a f => if ∀ t, c (f t) then x.1 a f else y.1 a f

theorem coherent (h : agree x y) : D.Compatible hk (choice c x y) := by
  intro i j hi hj f g
  change (if ∀ t, c (g (f t)) then D.entry x.val hi _ else D.entry y.val hi _) =
    along _ (if ∀ t, c (g t) then D.entry x.val hj g else D.entry y.val hj g)
  by_cases h' : ∀ t, c (g t)
  · rw [ite_eq_left h',ite_eq_left (fun t => h' (f t))]
    exact x.2 hi hj f g
  rw [ite_eq_right h',← y.2 hi hj f g]
  by_cases h'' : ∀ t, c (g (f t))
  · rw [ite_eq_left h'']
    apply missing h hi hj f g
    intro hf
    apply h'
    intro t
    obtain ⟨s,rfl⟩ := hf t
    exact h'' s
  rw [ite_eq_right h'']

def color (h : agree x y) : D.Match hk n := ⟨choice c x y,coherent c h⟩

theorem agree_color (h : agree x y) : agree (color c h) x := by
  apply Subtype.ext
  funext i f
  have hi := Nat.le_of_lt_succ i.isLt
  have ht := hi.trans (Nat.le_succ k)
  change (if ∀ t, c (f t) then D.entry x.1 ht f else D.entry y.1 ht f) = D.entry x.1 ht f
  rw [small h hi,ite_self]

theorem full (h : agree x y) : color (fun _ => True) h = x := by
  apply Subtype.ext
  funext i f
  simp [color,choice]

theorem empty (h : agree x y) : color (fun _ => False) h = y := by
  apply Subtype.ext
  funext i f
  simp only [color,choice]
  split
  · rename_i e
    have he : i.val ≤ k := by
      by_contra! hl
      exact e ⟨0,by omega⟩
    exact small h he f
  rfl

theorem continuous_color {T : Type} [TopologicalSpace T] (x y : T → D.Match hk n)
    (hx : Continuous x) (hy : Continuous y) (he : ∀ t, agree (x t) (y t)) :
    Continuous (fun t => color c (he t)) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => continuous_pi fun f => ?_
  have h := Truncated.continuous_entry (D := D) (hk := hk) (Nat.le_of_lt_succ i.isLt) f
  change Continuous (fun t => if ∀ u, c (f u) then (x t).1 i f else (y t).1 i f)
  split
  · exact h.comp hx
  exact h.comp hy

end Coskeleton

end SharpPeriods.Hyperdescent
