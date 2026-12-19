module

public import PeriodSlots.Budget
public import PeriodCommon.Diagrams

@[expose] public section

/-!
# Transferring a budget to the analytic and sharp filtrations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Slots

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes Set SharpLN.Filtration

variable {a b n v F D d : ℕ} {L B : Assignment} {G : ℕ → ℕ}

def Priced (B : Assignment) (k F D : ℕ) (X : Set (RealSpace n)) : Prop :=
  Psi n X F ((F+3)*(D+F+2)^cadExponent k) ∧ B n X F D

theorem Priced.enlarge {X : Set (RealSpace n)} {k : ℕ} (h : Priced B k F d X)
    (hs : Common.Sharp L B G) (hd : d ≤ D) : Priced B k F D X := by
  refine ⟨h.1.enlarge le_rfl ?_,hs.structureTheorem.closed _ _ _ _ ((Cost.atom h.2).enlarge le_rfl hd)⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

def GraphBound (B : Assignment) (G : ℕ → ℕ) (F D : ℕ) (U : Set (RealSpace (b+a)))
    (g : RealSpace (b+a) → RealSpace v) :=
  Priced B (b+a) F D (branchGraph U (fun x y => y = g x)) ∧
    ∀ (p : RPoly (b+v)) (e : ℕ), p.totalDegree ≤ e →
      b₀ (polynomialZeros U g p) ≤ (↑((D+e+2)^G F) : ℕ∞)

theorem Priced.graph {U : Set (RealSpace (b+a))} {g : RealSpace (b+a) → RealSpace v}
    (h : Priced B (b+a) F D (branchGraph U (fun x y => y = g x))) (hs : Common.Sharp L B G) :
    GraphBound B G F D U g :=
  ⟨h,fun p _ hp => polynomial_zero_bound hs.structureTheorem h.2 p hp⟩

theorem Priced.union {ι : Type*} {N : ℕ} (s : Finset ι) (hs : s.Nonempty)
    (X : ι → Set (RealSpace n)) (f e k : ι → ℕ) (h : Common.Sharp L B G)
    (hX : ∀ i ∈ s, Priced B (k i) (f i) (e i) (X i))
    (he : ∀ i ∈ s, 0 < e i) (hk : ∀ i ∈ s, k i ≤ N) (hf : ∀ i ∈ s, f i ≤ F) :
    let E := ∑ i ∈ s, e i
    Psi n (⋃ i ∈ s, X i) F ((F+3)*((F+3)*E)^cadExponent N) ∧ B n (⋃ i ∈ s, X i) F E := by
  have hx := combined_sharp h.structureTheorem s X f e hs (fun i hi => (hX i hi).2)
  have hu := h.structureTheorem.closed _ _ _ _ ((Cost.atom hx).enlarge (Finset.sup_le hf) le_rfl)
  refine ⟨?_,hu⟩
  exact combined_cost s X f e k (h.structureTheorem.arity _ _ _ _ hu) hf he hk (fun i hi => (hX i hi).1)

end SharpPeriods.Slots
