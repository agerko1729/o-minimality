module

public import PeriodCech.Incoming
public import PeriodDiagramAtlas.Scalars

@[expose] public section

/-!
# The usual alternating Čech cocycle equation in local differential forms
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Diagram.Charted

variable {m : ℕ}

/-- Position is counted starting at zero in the increasing order. -/
def position (j : Index m) (a : Vertex m) := ((setAt j).filter (· < a)).card

theorem sign_eq (j : Index m) (a : Vertex m) : Cube.parity (setAt j) a = (-1 : ℂ) ^ position j a := by
  unfold Cube.parity Cube.swapSign position
  rw [← Finset.prod_filter,Finset.prod_const]

variable {b n : ℕ} {D : Diagram.Bundle (shape m) (RealSpace b)} {C : Diagram.Coordinates D}
  (Ω : Forms C) (t : RealSpace b) {j : Index m}

/-- On the intersection j, take the vertical derivative with the
column sign and the usual alternating sum of restrictions from
the immediate faces. The missing face consisting only of vertex
zero encodes the cone rather than an extra chart. -/
def alternating (g : RealSpace n → (D.fiber t).X j) (x : RealSpace n)
    (hg : ContDiffAt ℝ ⊤ ((C.place t j) ∘ g) x)
    (he : ∀ i e, ContDiffAt ℝ ⊤ ((C.place t i) ∘ (D.map i j e t) ∘ g) x) :=
  (-1 : ℂ) ^ level j * chooseBoundary n (Ω n.pred j) t (Diagram.Charted.test C t g x hg) (frame n) +
    ∑ v : Removable j, (-1 : ℂ) ^ position j v.val * chooseValue (Ω n (drop j v)) t
      (Diagram.Charted.test C t ((D.map _ _ (deletion j v) t) ∘ g) x (he _ _)) (frame n)

theorem alternating_eq (g : RealSpace n → (D.fiber t).X j) (x : RealSpace n)
    (hg : ContDiffAt ℝ ⊤ ((C.place t j) ∘ g) x)
    (he : ∀ i e, ContDiffAt ℝ ⊤ ((C.place t i) ∘ (D.map i j e t) ∘ g) x) :
    Ω.equation t g x hg he = alternating Ω t g x hg he := by
  unfold Forms.equation alternating
  apply congrArg₂ (· + ·) rfl
  let f (i : Index m) (e : (shape m).Edge i j) :=
    chooseValue (Ω n i) t (Diagram.Charted.test C t ((D.map i j e t) ∘ g) x (he _ _)) (frame n)
  simpa only [sign_eq] using incoming_sum j f

def Closed (k : ℕ) := ∀ n (j : Index m), n + level j = k+1 →
  ∀ (g : RealSpace n → (D.fiber t).X j) x hg he, alternating Ω t g x hg he = 0

theorem cocycle_iff (k : ℕ) : Ω.Cocycle t k ↔ Ω.Regular t k ∧ Closed Ω t k := by
  constructor
  · intro h
    refine ⟨h.regular,fun _ _ hn g x hg he => ?_⟩
    rw [← alternating_eq]
    exact h.identity _ _ hn g x hg he
  rintro ⟨hr,hc⟩
  refine ⟨hr,fun _ _ hn g x hg he => ?_⟩
  rw [alternating_eq]
  exact hc _ _ hn g x hg he
end SharpPeriods.Cech
