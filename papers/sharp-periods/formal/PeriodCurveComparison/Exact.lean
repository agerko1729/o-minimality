module

public import PeriodCurveComparison.Rationality
public import PeriodAlgebraicBundleLine.Rotation

@[expose] public section

/-!
# Descent from slit domains to algebraic sections
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

open AlgebraicBundleLine (Cut)
variable {s : Finset ℂ} (C : Cut s) {r : ℕ}
variable {A : ℂ → Mat r} {b : ℂ → Vector r}

theorem side (u : Bool) : C.U u ⊆ line s := by
  change _ ⊆ (s : Set ℂ)ᶜ
  rw [← C.union]
  cases u
  · exact subset_union_right
  · exact subset_union_left

theorem at_side (u : Bool) (i) : C.sample i ∈ C.U u := by
  cases u
  · exact (C.sample_mem i).2
  · exact (C.sample_mem i).1

theorem primitives (h : Hol A (line s)) (hb : Rational s b) (u : Bool) (z : ℂ)
    (hz : z ∈ C.U u) (v : Vector r) : ∃ y, Solves A (C.U u) b y ∧ y z = v :=
  primitive (C.openU u) (h.mono (side C u)) (hb.on (side C u)) hz v

theorem descent (h : Nilpotent s A) (hb : Rational s b) {x y : ℂ → Vector r}
    (hx : Solves A (C.U true) b x) (hy : Solves A (C.U false) b y)
    (e : ∀ i, x (C.sample i) = y (C.sample i)) :
    ∃ w, Rational s w ∧ Solves A (line s) b w ∧ EqOn w x (C.U true) ∧ EqOn w y (C.U false) := by
  have hm (z : ℂ) (hz : z ∈ C.U true ∩ C.U false) :
      ∃ i, JoinedIn (C.U true ∩ C.U false) (C.sample i) z := by
    obtain ⟨i,hi⟩ := C.sample_joined z hz
    exact ⟨i,hi.symm⟩
  obtain ⟨w,hw,h₁,h₂⟩ := glue C.sample (C.openU true) (C.openU false) C.union hm h.hol hb hx hy e
  exact ⟨w,h.rational hb hw,hw,h₁,h₂⟩

end SharpPeriods.CurveComparison
