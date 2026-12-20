module

public import PeriodRelativeBettiDescent.Prism

@[expose] public section

/-!
# Integral subdivision subordinate to a relatively open cover
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Descent

open scoped BigOperators

open Set Cycles IntegralChains
open scoped Classical

variable {X : Type} [TopologicalSpace X] (U W : Set X) {n : ℕ}

def Relation := (U ×ˢ U) ∪ (W ×ˢ W)

def OpenIn (A B : Set X) := IsOpen ((Subtype.val : A → X) ⁻¹' B)

theorem small_chain (hU : OpenIn (U ∪ W) U) (hW : OpenIn (U ∪ W) W) {c : Chain X n}
    (hc : c ∈ L (U ∪ W) n) : ∃ k, Chains.repeated X n k (IntegralChains.scalar c) ∈
      Chains.supports (Chains.small (Relation U W) n) := by
  obtain ⟨v,rfl⟩ := hc
  let T := U ∪ W
  let S := Relation ((Subtype.val : T → X) ⁻¹' U) ((Subtype.val : T → X) ⁻¹' W)
  have ho : IsOpen S := (hU.prod hU).union (hW.prod hW)
  have hd (x : T) : (x,x) ∈ S := x.2.imp (fun t => ⟨t,t⟩) (fun t => ⟨t,t⟩)
  obtain ⟨k,hk⟩ := (Chains.small_chain ho hd (IntegralChains.scalar v)).exists
  refine ⟨k,?_⟩
  rw [mapping_eq,Chains.repeated_natural]
  refine Chains.supports_push ?_ hk
  exact fun _ h x y => h x y

theorem split (hU : OpenIn (U ∪ W) U) (hW : OpenIn (U ∪ W) W)
    {V : Set X} {c : Chain X n} (hc : c ∈ L (U ∪ W) n) (hd : down X n c ∈ L V n.pred) :
    ∃ a ∈ L U n, ∃ b ∈ L W n, down X n (a+b) ∈ L V n.pred ∧ Reduces (U ∪ W) V c (a+b) := by
  obtain ⟨k,hk⟩ := small_chain U W hU hW hc
  obtain ⟨v,_,hv,hh,he⟩ := iteration hc hd k
  rw [← hh,supports_iff] at hk
  have hy : v ∈ L U n ⊔ L W n := by
    simp only [supported,supports,← Finsupp.supported_union]
    intro σ hσ
    by_cases hs : ∀ x, σ x ∈ U
    · exact Or.inl hs
    push Not at hs
    obtain ⟨x,hx⟩ := hs
    exact Or.inr fun y => ((hk hσ x y).resolve_left fun t => hx t.1).2
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
  exact ⟨a,ha,b,hb,hv,he⟩

end SharpPeriods.RelativeBetti.Descent
