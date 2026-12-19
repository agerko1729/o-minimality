module

public import PeriodCycles.Tests
public import PeriodDomains.Consequences

@[expose] public section

/-!
# Pullback by rational coefficient maps without changing the fiber format
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Slots

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes Set MvPolynomial

open scoped Classical

variable {a b d : ℕ}

structure Map (b a : ℕ) where
  num : Fin a → RPoly b
  den : Fin a → RPoly b

namespace Map

variable (M : Map b a)

def value (x : RealSpace b) (i : Fin a) := eval x (M.num i) / eval x (M.den i)

def regular (x : RealSpace b) := ∀ i, eval x (M.den i) ≠ 0

def degrees (d : ℕ) := ∀ i, (M.num i).totalDegree ≤ d ∧ (M.den i).totalDegree ≤ d

def lift (a : ℕ) (p : RPoly b) : RPoly (b+a) := rename (Fin.castAdd a) p

theorem eval_lift (p : RPoly b) (z : RealSpace (b+a)) :
    eval z (lift a p) = eval (initial z) p := eval_rename _ _ _

theorem lift_degree (a : ℕ) (p : RPoly b) : (lift a p).totalDegree ≤ p.totalDegree :=
  totalDegree_rename_le _ _

def condition (j : Fin a × Bool) : RPoly (b+a) :=
  if j.2 then X (j.1.natAdd b) * lift a (M.den j.1) - lift a (M.num j.1) else lift a (M.den j.1)

def tests (s : Finset (RPoly b)) : Finset (RPoly (b+a)) :=
  s.image (lift a) ∪ Finset.univ.image M.condition

def incidence (U : Set (RealSpace b)) :=
  {z : RealSpace (b+a) | initial z ∈ U ∧ M.regular (initial z) ∧ suffix z = M.value (initial z)}

theorem test (U : Set (RealSpace b)) (z : RealSpace (b+a)) :
    z ∈ M.incidence U ↔ initial z ∈ U ∧ ∀ i,
      eval z (M.condition (i,false)) ≠ 0 ∧ eval z (M.condition (i,true)) = 0 := by
  simp only [condition,Bool.false_eq_true,↓reduceIte,map_sub,map_mul,eval_X,eval_lift,sub_eq_zero]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨hr,he⟩ i
    refine ⟨hr i,?_⟩
    rw [← suffix_apply z i,he]
    exact div_mul_cancel₀ _ (hr i)
  · intro h
    exact ⟨fun i => (h i).1,funext fun i => (eq_div_iff (h i).1).mpr (by rw [suffix_apply]; exact (h i).2)⟩

theorem same_signs {U : Set (RealSpace b)} {s : Finset (RPoly b)} (hu : Invariant s U) :
    ∀ x y, y ∈ Delineation.region (M.tests s) x →
      (x ∈ M.incidence U ↔ y ∈ M.incidence U) ∧ initial y ∈ Delineation.region s (initial x) := by
  intro x y h
  have hx : initial y ∈ Delineation.region s (initial x) := by
    intro p hp
    have hi := h (lift a p) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
    simpa only [eval_lift] using hi
  have hq (j : Fin a × Bool) : eval x (M.condition j) = 0 ↔ eval y (M.condition j) = 0 :=
    (h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))).2
  refine ⟨?_,hx⟩
  rw [test,test]
  exact and_congr (hu _ _ hx) (forall_congr' fun i => and_congr (hq (i,false)).not (hq (i,true)))

theorem invariant {U : Set (RealSpace b)} {s : Finset (RPoly b)} (hu : Invariant s U) :
    Invariant (M.tests s) (M.incidence U) := fun x y h => (M.same_signs hu x y h).1

theorem cuts {ι : Type*} {U : Set (RealSpace b)} {s : Finset (RPoly b)} {l : RealSpace b → ι}
    (hu : Invariant s U) (hl : ∀ x ∈ U, ∀ y ∈ Delineation.region s x, l y = l x) :
    CutDomain (M.tests s) (M.incidence U) (l ∘ initial) := by
  intro x y h
  obtain ⟨he,hx⟩ := M.same_signs hu x y h.signs
  exact ⟨he,fun hv => hl _ hv.1 _ hx⟩

end Map

end SharpPeriods.Slots
