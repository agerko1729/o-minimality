module

public import PeriodSaitoVanishing.Arrows

@[expose] public section

/-!
# Canonical weights for the open direct image of a meromorphic connection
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


def Filtered (L : Flag O (Row K r)) :=
  (∀ k,Stable A (L k) ∧ Localizes (L k) (W (k-1))) ∧
  Support d q (nearby W) (fun k => grade A 0 (L k)) ∧
  Relative (N h 0) (fun k => grade A 0 (L k)) (monodromy h M)

namespace Input
variable {h W M} (p : Input h W M)
include p

theorem extension (k : ℤ) : Extends (W (k-1)) (weights h W M k) (direct h W M k) :=
  SaitoDifferential.constructs h (p.flat _) (p.between _)

theorem filtered : Filtered h W M (direct h W M) := by
  refine ⟨fun k => ⟨(p.extension k).1,(p.extension k).2.1⟩,?_⟩
  rw [funext (fun k => (p.extension k).2.2),← vanishing_log]
  exact ⟨p.data.support,p.data.relative⟩

theorem canonical (L : Flag O (Row K r)) : Filtered h W M L ↔ L=direct h W M := by
  refine ⟨fun a => ?_,fun e => e.symm ▸ p.filtered⟩
  have z := a.2
  rw [← vanishing_log] at z
  have e := (KashiwaraGlue.verified.canonical p.data _).mp z
  exact funext fun k => (SaitoDifferential.iff_eq h (p.flat _) (p.between k)).mp
    ⟨(a.1 k).1,(a.1 k).2,congrFun e k⟩

theorem increases : Monotone (direct h W M) := by
  intro i j c
  obtain ⟨u,a,r⟩ := p.extension i
  obtain ⟨v,b,s⟩ := p.extension j
  refine SaitoDifferential.determines h (p.flat _) v b u ?_ ?_
  · exact fun _ t => p.bounded.mono (sub_le_sub_right c 1) (a.le t)
  rw [r,s]
  exact p.data.bounded.mono c

theorem finite : Bounded (direct h W M) := by
  obtain ⟨a,v⟩ := p.bounded.first
  obtain ⟨b,w⟩ := p.bounded.last
  obtain ⟨c,u⟩ := p.data.bounded.last
  refine ⟨p.increases,⟨a+1,bot_unique ?_⟩,⟨max (b+1) c,top_unique ?_⟩⟩
  · intro x t
    have y := (p.extension (a+1)).2.1.le t
    rw [add_sub_cancel_right,v] at y
    exact y
  let j := max (b+1) c
  have g : W (j-1)=⊤ := top_unique (w.ge.trans (p.bounded.mono (by dsimp [j];omega)))
  have f : weights h W M j=⊤ := top_unique (u.ge.trans (p.data.bounded.mono (le_max_right _ _)))
  obtain ⟨x,y,z⟩ := p.extension j
  exact SaitoDifferential.determines h (p.flat _) x y (fun _ _ => Submodule.mem_top)
    (by rw [g];exact le_rfl) (by rw [z,f];exact le_top)
end Input


end SharpPeriods.SaitoVanishing
