module

public import PeriodCriterion.Separate
public import PeriodCriterion.Polynomial
public import PeriodCriterion.Reduct
public import PeriodCriterion.Plain
public import PeriodCriterion.Shift

@[expose] public section

/-!
# The regular real zero criterion, including the exponential and all reducts
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation Extension Set AnnularRecursion

abbrev Lists := ∀ n k, RationalList n k → Prop

def entries (R : Lists) : Family := fun n k A =>
  ∃ S, R n k S ∧ S.entry = A

def partialBound (R : Lists) (g : ℕ → ℕ) : Prop :=
  ∀ n k (A : RationalList n k), R n k A → A.degree ≤ g A.level

def combined (g : ℕ → ℕ) (F : ℕ) := (F*F+1)*runningMax g F

theorem combined_pr {g : ℕ → ℕ} (hg : Primrec g) : Primrec (combined g) :=
  Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.nat_mul.comp .id .id)) (runningMax_primrec hg)

theorem common_bound {R : Lists} {g : ℕ → ℕ} (hg : partialBound R g) :
    DegreeBound (entries R) (combined g) := by
  rintro n k A ⟨S,hS,rfl⟩
  let F := max (n+k) S.level
  have hn : n ≤ F := by unfold F; omega
  have hk : k ≤ F := by unfold F; omega
  exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.mul_le_mul hk hn))
    ((hg _ _ _ hS).trans (le_runningMax _ (le_max_right _ _)))

def language (R : Lists) := withExp (Graphs (entries R))

theorem graph_price {R : Lists} {n k : ℕ} {A : RationalList n k} (ha : R n k A) :
    Cost (language R) (n+k) A.entry.param.graph (max (n+k) A.level) 1 :=
  Cost.atom (.inl (Cost.atom (.graph A.entry ⟨A,ha,rfl⟩)))

theorem exp_price (R : Lists) : Cost (language R) 2 expGraph 2 1 :=
  Cost.atom (.inr .graph)

structure Conclusion (R : Lists) (A : Assignment) (H : ℕ → ℕ) : Prop where
  sharp : Sharp (language R) A H
  expressions : ∀ n X F D, Cost (language R) n X F D →
    Cost A n X F D ∧ b₀ X ≤ (↑((D+2)^(2*H F)) : ℕ∞)
  graphs : ∀ n k (S : RationalList n k), R n k S →
    Cost A (n+k) S.entry.param.graph (max (n+k) S.level) 1
  exp : Cost A 2 expGraph 2 1
  reduct : ∀ T, Conservative T (language R) → ∃ B, Restricted A T B (reductRate H)

theorem conclusion {R : Lists} {A : Assignment} {H : ℕ → ℕ} (h : Sharp (language R) A H) :
    Conclusion R A H :=
  ⟨h,fun _ _ _ _ hx => ⟨exact_cost h.generators hx,h.components (exact_cost h.generators hx)⟩,
    fun _ _ _ ha => exact_cost h.generators (graph_price ha),
    exact_cost h.generators (exp_price R),fun _ hr => restriction h hr⟩

def Claims : Prop :=
  (∀ R g, partialBound R g → PolynomialBound (entries R) → ∃ A H, Conclusion R A H) ∧
  ∀ R g e, partialBound R g → ZeroBound (entries R) e → Primrec g → Primrec e →
    ∃ A H, Primrec H ∧ Primrec (reductRate H) ∧
      Primrec (fun F => 2*H F) ∧ Conclusion R A H

/-- Covers arbitrary list dimensions and lengths by charging graph arity. -/
theorem verified : Claims := by
  constructor
  · intro R g hg hp
    obtain ⟨e,he⟩ := hp.power
    obtain ⟨A,H,h,_⟩ := exponential (plain (common_bound hg) he)
    exact ⟨A,H,conclusion h⟩
  intro R g e hg he pg pe
  obtain ⟨A,H,h,hp⟩ := exponential (plain (common_bound hg) he)
  have p := hp (plainRate_pr (combined_pr pg) pe)
  exact ⟨A,H,p,reductRate_primrec p,Primrec.nat_mul.comp (.const 2) p,conclusion h⟩

end SharpPeriods.Criterion
