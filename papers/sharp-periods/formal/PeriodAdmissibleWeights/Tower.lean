module

public import PeriodAdmissibleWeights.Reflect

@[expose] public section

/-!
# Iterating the kernel and image formula in increasing weight
-/

noncomputable section

namespace SharpPeriods.AdmissibleWeights

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

variable {l : ℕ} (N : Module.End R V) (W : Fin (l+1) → Submodule R V) (c : Fin l → ℤ)

structure Chain : Prop where
  first : W 0 = ⊥
  last : W (Fin.last l) = ⊤
  weights : Monotone W
  centers : Monotone c
  stable : ∀ i, MapsTo N (W i) (W i)

/-- A formula determined by the initial data, whether or not the
relative filtration exists. -/
def tower : Fin (l+1) → ℤ → Submodule R V :=
  Fin.induction (fun _ => ⊥) fun i p => step N (W i.succ) (c i) p

theorem zero : tower N W c 0 = fun _ => ⊥ := Fin.induction_zero _ _

theorem succ (i : Fin l) :
    tower N W c i.succ = step N (W i.succ) (c i) (tower N W c i.castSucc) :=
  Fin.induction_succ _ _ i

def candidate := tower N W c (Fin.last l)

def Obstruction (i : Fin l) (r : ℕ) := Test N (W i.castSucc) (W i.succ) (c i) (tower N W c i.castSucc) r

/-- At most `l * (n-1)` inclusions when `N^n = 0`. -/
def Passes (n : ℕ) := ∀ (i : Fin l) (r : ℕ), 0<r → r<n → Obstruction N W c i r

variable {N W c} (h : Chain N W c) {n : ℕ} (hn : N^n=0) (ht : Passes N W c n)

namespace Chain

include h hn ht

theorem build (j : Fin (l+1)) {d : ℤ} {Y : Submodule R V} (hw : W j ≤ Y) (hy : MapsTo N Y Y)
    (hc : ∀ i : Fin l, i.succ ≤ j → c i ≤ d) : Layer N (W j) Y d (tower N W c j) := by
  induction j using Fin.induction generalizing d Y with
  | zero =>
    rw [zero,h.first]
    refine ⟨bot_le,?_,hy,fun _ => le_rfl,monotone_const,?_,⟨0,rfl⟩,⟨0,rfl⟩,fun _ _ _ => inf_le_left⟩
    · rw [← h.first];exact h.stable _
    intro _
    rw [← h.first];exact h.stable _
  | succ i ih =>
    have a := ih (d:=c i) (h.weights (Fin.castSucc_le_succ i)) (h.stable _) (fun b hb =>
      h.centers (Fin.succ_le_succ_iff.mp (hb.trans (Fin.castSucc_le_succ i))))
    rw [succ]
    exact a.following hn (a.bounded hn (ht i)) hw hy (hc i le_rfl)

theorem layer (i : Fin l) : Layer N (W i.castSucc) (W i.succ) (c i) (tower N W c i.castSucc) :=
  h.build hn ht _ (h.weights (Fin.castSucc_le_succ i)) (h.stable _) fun _ hi =>
    h.centers (Fin.succ_le_succ_iff.mp (hi.trans (Fin.castSucc_le_succ i)))

theorem tests (i : Fin l) (r : ℕ) : Obstruction N W c i r :=
  (h.layer hn ht i).bounded hn (ht i) r

theorem final_layer : ∃ d,Layer N ⊤ ⊤ d (candidate N W c) := by
  obtain ⟨d,hd⟩ := (Set.finite_range c).bddAbove
  have a := h.build hn ht (Fin.last l) le_rfl (h.stable _) (fun i _ => hd (Set.mem_range_self i))
  rw [h.last] at a
  exact ⟨d,a⟩

end Chain

end SharpPeriods.AdmissibleWeights
