module

public import PeriodSaitoVanishing.Index
public import PeriodSaitoVanishing.Image

@[expose] public section

/-!
# Strict compatibility of the shifted direct image weights with all Hodge and V steps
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
open BoundaryFiltered (Cut graded term)
variable {l : ℕ} {c : Fin l → ℤ} {U : Fin (l+1) → Submodule K (Row K r)}
  {F : ℤ → Submodule K (Row K r)} (g : BoundaryFiltered.Hodge A F) (P : Submodule O (Row K r))
  (z : Cut A P) (a : BoundaryFlag.Flags F U)
  (w : Chain U c) (p : ∀ i,MapsTo (operator A) (U i) (U i))

def Compatible (L : Flag O (Row K r)) := ∀ j,SaitoDifferential.Compatible g P (L j)
def Joint (L : Flag O (Row K r)) := ∀ j b i,
    grade A b (term g P i⊓L j)=graded b g P i⊓grade A b (L j)

variable (L : Flag O (Row K r)) (t : ∀ k,Stable A (L k) ∧ Localizes (L k) (steps U c (k-1)))
include h z a w p t
theorem strict (v : BoundaryPull.Covered A F U) : Compatible g P L ∧ Joint g P L := by
  have e (k : ℤ) : SaitoDifferential.Compatible g P (L k) ∧
      ∀ b i,grade A b (term g P i⊓L k)=graded b g P i⊓grade A b (L k) := by
    obtain ⟨s,u⟩ := t k
    obtain ⟨j,f⟩ := w.at_step (k-1)
    rw [f] at u
    have y := (BoundaryCompatibility.active_iff h g P z a p).mp v j
    exact ⟨SaitoDifferential.compatible h g P z (p j) s u y,SaitoDifferential.joint h (p j) s u g P z y⟩
  exact ⟨fun k => (e k).1,fun k => (e k).2⟩

theorem detect : BoundaryPull.Covered A F U ↔ Compatible g P L := by
  refine ⟨fun v => (strict h g P z a w p L t v).1,fun u => ?_⟩
  apply (BoundaryEigen.c1 h a).mpr
  intro b e i j
  have match_step : ∃ k,steps U c (k-1)=U i := by
    cases i using Fin.cases with
    | zero =>
      obtain ⟨k,f⟩ := w.bounded.first
      exact ⟨k+1,by rw [add_sub_cancel_right,f,w.first]⟩
    | succ i => exact ⟨c i+1,by rw [add_sub_cancel_right,w.exact_step]⟩
  obtain ⟨k,f⟩ := match_step
  obtain ⟨s,r⟩ := t k
  rw [f] at r
  exact SaitoDifferential.restores h g P z (p i) s r (u k) e.1 j


end SharpPeriods.SaitoVanishing
