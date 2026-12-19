module

public import PeriodSlots.Estimate
public import PeriodRealized.Estimates

@[expose] public section

/-!
# Rational substitution for direct periods, diagram periods and integrals
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Slots

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes Set SharpLN.Filtration

variable {a b N d : ℕ} {L B : Assignment} {G K : ℕ → ℕ}

namespace Map

variable (M : Map b a) {s : Finset (RPoly b)} {U : Set (RealSpace b)}
  {ι : Type} {l : RealSpace b → ι} {f : RealSpace (b+a) → ℂ}

/-- The domain budget already includes branch cuts. -/
def degree (a : ℕ) (s : Finset (RPoly b)) (d : ℕ) := testBudget s + 2*a*(d+2)

theorem direct (hs : Common.Sharp L B G) (hr : Realized.Results B G K)
    (hn : b+a+2 ≤ N) (hm : M.degrees d) (hu : Invariant s U)
    (hl : ∀ x ∈ U, ∀ y ∈ Delineation.region s x, l y = l x)
    {X : Type} [TopologicalSpace X] (A : Intrinsic.Sections a X) (hA : A.Syntax N)
    (hv : ∀ z ∈ M.incidence U, suffix z ∈ A.used)
    (hf : A.pairing.Continuation (M.incidence U) (l ∘ initial) f) :
    GraphBound B G (K N) (degree a s d) (M.incidence U) (fun z i => Cycles.coord i (f z)) := by
  obtain ⟨hp,hb,_⟩ := hr.1.1.2.2.1 _ _ _ _ _ A _ _ _ _ _ hn hA hv (M.cuts hu hl) hf
  have hc : Priced B (b+a) (K N) (testBudget (M.tests s)) _ := ⟨hp,hb⟩
  exact (hc.enlarge hs (M.budget s hm)).graph hs

theorem diagram (hs : Common.Sharp L B G) (hr : Realized.Results B G K)
    (hk : N ≤ K N) (hn : b+a+2 ≤ N) (hm : M.degrees d) (hu : Invariant s U)
    (hl : ∀ x ∈ U, ∀ y ∈ Delineation.region s x, l y = l x)
    (A : Diagram.Charted.Sections a) (hA : A.Syntax N)
    (hv : ∀ z ∈ M.incidence U, suffix z ∈ A.used)
    (hf : A.pairing.Continuation (M.incidence U) (l ∘ initial) f) :
    GraphBound B G (K N) (degree a s d) (M.incidence U) (fun z i => Cycles.coord i (f z)) := by
  let Z : Diagram.Branch b a 2 N 0 :=
    ⟨hn,le_rfl,ι,l ∘ initial,M.incidence U,M.tests s,M.cuts hu hl,A.pairing,Cycles.coord,f,hf⟩
  have hZ : Diagram.Charted.Presented Z := ⟨A,hA,rfl,hv⟩
  obtain ⟨hp,hb,_⟩ := hr.2.1.unquantified hk Z hZ
  have hc : Priced B (b+a) (K N) (testBudget (M.tests s)) Z.graph := ⟨hp,hb⟩
  exact (hc.enlarge hs (M.budget s hm)).graph hs

open Volumes

theorem integral {m : ℕ} (hs : Common.Sharp L B G) (hr : Realized.Results B G K)
    (hn : b+a+2 ≤ N) (ha : m ≤ N) (hm : M.degrees d) (hu : Invariant s U)
    (A : RealSpace a → Set (RealSpace m)) (w : RealSpace a → RealSpace m → ℝ)
    (hA : TemplateBound (familyGraph A w) N) :
    let V := M.incidence U ∩ suffix ⁻¹' convergence A w
    GraphBound B G (K N) (degree a s d) V (fun z (_ : Fin 1) => Volumes.value A w (suffix z)) ∧
      Priced B (b+a) (K N) (degree a s d) (initial '' V) := by
  obtain ⟨hp,hp',hb,hb',_⟩ := hr.1.1.2.1 _ _ _ _ _ _ (M.invariant hu) hn ha A w hA
  have hx : Priced B (b+a) (K N) (testBudget (M.tests s)) _ := ⟨hp,hb⟩
  have hy : Priced B (b+a) (K N) (testBudget (M.tests s)) _ := ⟨hp',hb'⟩
  exact ⟨(hx.enlarge hs (M.budget s hm)).graph hs,hy.enlarge hs (M.budget s hm)⟩

end Map

end SharpPeriods.Slots
