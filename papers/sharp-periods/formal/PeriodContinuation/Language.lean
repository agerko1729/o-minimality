module

public import PeriodContinuation.Criteria
public import PeriodCommon.Languages

@[expose] public section

/-!
# An analytic reduct containing scalar branches of algebraic differentials
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Continuation

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal Set MvPolynomial AlgebraicChart SharpLN.Filtration

/-- Graphs of a single-valued output on a semialgebraic
pullback of a regular singular principal system. The assigned
indices name generators and do not impose any sharp costs. -/
inductive FlatGraphs : Assignment
  | graph {n r k d b v e : ℕ} {B : Ordinary n r} {P : CPoly n} {C : Ordinary.Numerators n r}
      (hp : P ≠ 0) (hB : B.OnPrincipal P C) (hc : Regular P C)
      (I : Input k n d b) (hi : MapsTo (baseMap I.map) I.source {x | eval x P ≠ 0})
      (Q : Horizontal.Pairing k r v e) (hq : Q.regular I.source)
      (f : RealSpace k → RealSpace (v+v)) (hf : Paired B I.source (baseMap I.map) Q f) :
      FlatGraphs ((v+v)+k) (valueGraph I.source f) ((v+v)+k) 1

theorem flat_in_box : Common.InBox FlatGraphs := by
  intro n X F D h
  cases h with
  | graph hp hB hc I hi Q hq f hf =>
    obtain ⟨J,hJ⟩ := regular hp hB hc _ _ _ _ _
    exact ⟨_,_,hJ I hi Q f hq hf⟩

theorem flat_sharp : ∃ B G, Common.Sharp FlatGraphs B G := flat_in_box.sharp

theorem flat_scope {L : Assignment} (h : Common.Scope L) :
    Common.Scope (Templates.Together L FlatGraphs) := h.together flat_in_box

end SharpPeriods.Continuation
