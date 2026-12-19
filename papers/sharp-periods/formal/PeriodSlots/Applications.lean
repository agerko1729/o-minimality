module

public import PeriodSlots.Periods
public import PeriodSlots.Substitution
public import PeriodRealized

@[expose] public section

/-!
# Closed graph bounds in terms of the domain and coefficient degrees
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Slots

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes Set SharpLN.Filtration

def Prices (B : Assignment) (G K : ℕ → ℕ) :=
  ∀ b a N d (M : Map b a) (s : Finset (RPoly b)) (U : Set (RealSpace b))
    (ι : Type) (l : RealSpace b → ι), b+a+2 ≤ N → M.degrees d → Invariant s U →
    (∀ x ∈ U, ∀ y ∈ Delineation.region s x, l y = l x) →
    let T := M.incidence U
    let D := testBudget s + 2*a*(d+2)
    (∀ (X : Type) (_ : TopologicalSpace X) (A : Intrinsic.Sections a X) (I : RealSpace (b+a) → ℂ),
      A.Syntax N → (∀ z ∈ T, suffix z ∈ A.used) → A.pairing.Continuation T (l ∘ initial) I →
      GraphBound B G (K N) D T (fun z i => Cycles.coord i (I z))) ∧
    (∀ (A : Diagram.Charted.Sections a) (I : RealSpace (b+a) → ℂ),
      A.Syntax N → (∀ z ∈ T, suffix z ∈ A.used) → A.pairing.Continuation T (l ∘ initial) I →
      GraphBound B G (K N) D T (fun z i => Cycles.coord i (I z))) ∧
    ∀ m (A : RealSpace a → Set (RealSpace m)) (w : RealSpace a → RealSpace m → ℝ), m ≤ N →
      TemplateBound (Volumes.familyGraph A w) N →
      let V := T ∩ suffix ⁻¹' Volumes.convergence A w
      GraphBound B G (K N) D V (fun z (_ : Fin 1) => Volumes.value A w (suffix z)) ∧
        Priced B (b+a) (K N) D (initial '' V)

theorem prices {L B : Assignment} {G K : ℕ → ℕ} (hs : Common.Sharp L B G)
    (hr : Realized.Results B G K) (hk : ∀ n, n ≤ K n) : Prices B G K :=
  fun _ _ N _ M _ _ _ _ hn hd hu hl =>
    ⟨fun _ _ A _ ha hv hf => M.direct hs hr hn hd hu hl A ha hv hf,
      fun A _ ha hv hf => M.diagram hs hr (hk N) hn hd hu hl A ha hv hf,
      fun _ A w hm ha => M.integral hs hr hn hm hd hu A w ha⟩

def Conclusion (L : Assignment) :=
  ∃ B G, Common.Sharp L B G ∧ Realized.Results B G periodFormat ∧
    Prices B G periodFormat ∧ Prices B G (Counts.upper 630)

theorem rates {L : Assignment} (h : Realized.Conclusion L) : Conclusion L := by
  obtain ⟨B,G,hs,hp,hq,_⟩ := h
  have hh (n) : n ≤ Counts.upper 630 n := Counts.ascend _ _
  exact ⟨B,G,hs,hp,prices hs hp (fun n => (hh n).trans (Counts.budget (by omega))),
    prices hs hq hh⟩

def PriceClaims := (∀ K, Conclusion (Realized.Generators K)) ∧ ∀ L, Common.Scope L → Conclusion L

theorem prices_verified : PriceClaims :=
  ⟨fun K => rates (Realized.conclusion (Realized.scope_periods K)),fun _ h => rates (Realized.conclusion h)⟩

end SharpPeriods.Slots
