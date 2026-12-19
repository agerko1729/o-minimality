module

public import PeriodCriterion.Tubes
public import PeriodCriterion.Tensors

@[expose] public section

/-!
# Every compact source is captured by a product with bounded free variables
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set

variable {m b c d F : ℕ} {W H : Set (RealSpace m)} {C : Family}

/-- Only free variables are truncated. The list inputs keep their entire boxes. -/
theorem truncate (h : BlockProduct (ListBlocks C) m W H b c d) (R : ℝ) (hc : c ≤ F) :
    ∃ n r, ∃ P : Param n m, n ≤ m ∧ r ≤ m ∧ Products C F P b r ∧
      Nonempty (Dynamics P (b*F)) ∧ P.graph ⊆ H ∧
      ∀ z ∈ H, (∀ i, |z i| < R) → z ∈ P.graph := by
  induction h with
  | free n =>
    let a : RealSpace n := fun _ => -R
    let b : RealSpace n := fun _ => R
    refine ⟨n,n,.free a b,le_rfl,le_rfl,.free a b,⟨(Dynamics.free a b).mono (by omega)⟩,
      subset_univ _,fun z _ hz => ⟨z,fun i => abs_lt.mp (hz i),rfl⟩⟩
  | block h =>
    cases h with
    | graph A hA =>
      have h₁ : A.level ≤ F := by unfold Entry.blockFormat Entry.format at hc; omega
      have h₂ : A.degree ≤ 1*F := by unfold Entry.blockFormat Entry.width at hc; omega
      exact ⟨_,0,A.param,by omega,by omega,.list A hA h₁,⟨A.dynamics.mono h₂⟩,
        Subset.rfl,fun _ hz _ => hz⟩
  | prod _ _ ih ih' =>
    obtain ⟨n,r,P,hn,hr,hP,⟨A⟩,h₁,h₂⟩ := ih ((le_max_left _ _).trans hc)
    obtain ⟨k,s,Q,hk,hs,hQ,⟨B⟩,h₃,h₄⟩ := ih' ((le_max_right _ _).trans hc)
    refine ⟨n+k,r+s,P.mul Q,by omega,by omega,hP.mul hQ,⟨(A.mul B).mono (by rw [add_mul])⟩,?_⟩
    rw [Param.mul_graph]
    exact ⟨fun _ hz => ⟨h₁ hz.1,h₃ hz.2⟩,fun _ hz hR =>
      ⟨h₂ _ hz.1 (fun i => hR _),h₄ _ hz.2 (fun i => hR _)⟩⟩

theorem source_product {X : Set (RealSpace m)} (hx : sources (ListBlocks C) m X F d) :
    ∃ (n : ℕ) (P : Param n m) (T : Set (RealSpace m)) (b r : ℕ), n ≤ F ∧
      Products C (F+1) P b r ∧ b ≤ F+1 ∧ r ≤ F+1 ∧
      Nonempty (Dynamics P ((F+1)*(F+1))) ∧ Signs T d ∧ X = T ∩ P.graph := by
  obtain ⟨hm,W,H,b,c,u,v,T,h,hb,hc,hd,_,_,hT,he⟩ := hx
  obtain ⟨R,hR⟩ := T.isCompact.isBounded.subset_ball 0
  obtain ⟨n,r,P,hn,hr,hP,⟨A⟩,h₁,h₂⟩ := truncate h R (show c ≤ F+1 by omega)
  refine ⟨n,P,T,b,r,by omega,hP,by omega,by omega,
    ⟨A.mono (Nat.mul_le_mul_right _ (by omega))⟩,hT.mono (by omega),?_⟩
  rw [he]
  refine Subset.antisymm ?_ (inter_subset_inter_right _ h₁)
  rintro z ⟨hz,hh⟩
  have hi : ‖z‖ < R := by simpa using hR hz
  exact ⟨hz,h₂ z hh (fun i => (norm_le_pi_norm z i).trans_lt hi)⟩

end SharpPeriods.Criterion
