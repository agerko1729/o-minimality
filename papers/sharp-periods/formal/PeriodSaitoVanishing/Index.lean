module

public import PeriodSaitoVanishing.Arrows

@[expose] public section

/-!
# Reindexing by the actual weights commutes with the V-graded functor
-/

noncomputable section

namespace SharpPeriods.SaitoVanishing

open Set Function Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV BoundaryMinimal
open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryCyclic (meet)
set_option autoImplicit false

open KashiwaraGlue (Flag Bounded Relative Data glue Support)
open SaitoDifferential (Localizes Extends Between moduleStep)
variable {r : ℕ} {A : Sq K r} (h : Specializable A)
  (W : Flag K (Row K r)) (M : Flag ℂ (Gr A (0+1)))
local notation "d" => backward h 0
local notation "q" => forward h 0
local notation "B" => N h (0+1)


open KashiwaraWeights (Chain steps)

section
variable {R P T H : Type} [CommRing R] [AddCommGroup P] [Module R P] [CommRing T] [AddCommGroup H] [Module T H]
  {l : ℕ} {c : Fin l → ℤ} {U : Fin (l+1) → Submodule R P} {L : Fin (l+1) → Submodule T H}

theorem chain_map (w : Chain U c) (v : Chain L c) (f : Submodule R P → Submodule T H)
    (e : ∀ i,f (U i)=L i) (j : ℤ) : f (steps U c j)=steps L c j := by
  obtain ⟨x,t⟩ := w.bounded.first
  obtain ⟨y,u⟩ := v.bounded.first
  have a (k : ℤ) (b : k≤min x y) : f (steps U c k)=steps L c k := by
    rw [bot_unique ((w.bounded.mono (b.trans (min_le_left _ _))).trans_eq t),
      bot_unique ((v.bounded.mono (b.trans (min_le_right _ _))).trans_eq u),← w.first,← v.first,e]
  induction j using Int.inductionOn' (b := min x y) with
  | zero => exact a _ le_rfl
  | pred k b _ => exact a _ (by omega)
  | succ k _ ih =>
    by_cases d' : ∃ i,c i=k+1
    · obtain ⟨i,o⟩ := d'
      rw [← o,w.exact_step,v.exact_step,e]
    have b : ∀ i,c i≠k+1 := by simpa using d'
    rw [KashiwaraWeights.empty _ _ _ b,KashiwaraWeights.empty L _ _ b,add_sub_cancel_right]
    exact ih
end

variable {l : ℕ} {c : Fin l → ℤ} {U : Fin (l+1) → Submodule K (Row K r)}
  (w : Chain U c)
abbrev inducedSteps (U : Fin (l+1) → Submodule K (Row K r)) (a : ℚ) (i : Fin (l+1)) := induced A a (U i)

include w in
theorem induced_chain (a : ℚ) : Chain (inducedSteps (A:=A) U a) c := by
  refine ⟨?_,?_,?_,w.strict⟩
  · apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    change x.val∈U 0 at hx
    rw [w.first] at hx
    rw [show x=0 from Subtype.ext hx,map_zero]
    exact Submodule.zero_mem _
  · unfold inducedSteps
    rw [w.last]
    exact grade_top a le_top
  exact fun _ _ t _ ⟨x,hx,e⟩ => ⟨x,w.mono t hx,e⟩

include w in
theorem indexed (a : ℚ) : (fun j => induced A a (steps U c j))=steps (inducedSteps U a) c :=
  funext (chain_map w (induced_chain w a) _ (fun _ => rfl))

include w in
theorem input (p : ∀ i,MapsTo (operator A) (U i) (U i))
    (m : RelativeMonodromy.Relative B (inducedSteps U (0+1)) c M) : Input h (steps U c) M := by
  refine ⟨w.bounded,?_,?_⟩
  · intro j
    obtain ⟨i,e⟩ := w.at_step j
    rw [e]
    exact p i
  unfold nearby
  rw [indexed w]
  exact (induced_chain w _).forward m


end SharpPeriods.SaitoVanishing
