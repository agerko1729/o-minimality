module

public import PeriodSlots.Placeholders

@[expose] public section

/-!
# The expanded template retains the quartic format
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Slots

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes Set MvPolynomial

variable {L h d n s b a k : ℕ}

/-- A placeholder may occur at any depth, even inside a power
or quotient numerator. The original constants are unchanged. -/
theorem tree_replacement (hc : count L h d ≤ a) (hn : n ≤ b+a+h)
    (σ : Fin (count L h d) → Fin n) (τ : Fin h → Fin n) (p : PolynomialTree (n+L))
    (hp : p.nodes ≤ s) (he : p.exponent ≤ s) :
    ∃ q : PolynomialTree n, (Tree.allowed p → Tree.allowed q) ∧
      q.nodes ≤ size s b h a d k ∧ q.exponent ≤ size s b h a d k ∧
      ∀ z, eval z q.poly = eval (plug (d := d) σ τ z) p.poly := by
  obtain ⟨g,hg,hs,hd,hv⟩ := substitutions σ τ
  let M := s+b+h+a+d+k+2
  let c := L*nodes h d+1
  have hs' : (Tree.replace g p).nodes ≤ c*s :=
    (Tree.nodes_replace g p (by omega : 1 ≤ c) hs).trans (Nat.mul_le_mul_left _ hp)
  have he' : (Tree.replace g p).exponent ≤ M :=
    Tree.exponent_replace g p (he.trans (by unfold M; omega)) (fun i => (hd i).trans (by unfold M; omega))
  have ht := Tree.written_le (by unfold M; omega : n ≤ M) (by unfold M; omega) _ he'
  have hh : (M+2)*(c*s+a) ≤ size s b h a d k :=
    (Nat.le_add_left _ s).trans (total_le hc)
  refine ⟨Tree.replace g p,fun ha => Tree.allowed_replace g p ha hg,?_,he'.trans start,?_⟩
  · exact (Tree.nodes_le _).trans (ht.trans
      ((Nat.mul_le_mul_left _ (hs'.trans (Nat.le_add_right _ a))).trans hh))
  · intro z
    rw [Tree.eval_replace,hv]

/-- The original Boolean operations are unrestricted. Only
the polynomial tests and their substitutions are counted. -/
theorem expanded_template (hc : count L h d ≤ a) (hn : n ≤ b+a+h)
    (σ : Fin (count L h d) → Fin n) (τ : Fin h → Fin n)
    {U : Set (RealSpace (n+L))} (hU : TemplateBound U s) :
    TemplateBound (plug (d := d) σ τ ⁻¹' U) (size s b h a d k) := by
  classical
  obtain ⟨S,hs,hu,hv⟩ := hU
  have H (p : S) : ∃ q : PolynomialTree n,
      q.nodes ≤ size s b h a d k ∧ q.exponent ≤ size s b h a d k ∧
      ∀ z, eval z q.poly = eval (plug (d := d) σ τ z) p.val := by
    obtain ⟨t,ht,he,hp⟩ := hv p p.property
    obtain ⟨q,_,hq,hd,heq⟩ := tree_replacement (k := k) hc hn σ τ t ht he
    exact ⟨q,hq,hd,by rwa [hp] at heq⟩
  choose q hn' he' heq using H
  let T := S.attach.image (fun p => (q p).poly)
  have hT : T.card ≤ s := Finset.card_image_le.trans (by rwa [Finset.card_attach])
  have hs' : s ≤ size s b h a d k := (by omega : s ≤ s+b+h+a+d+k+2) |>.trans start
  refine ⟨T,hT.trans hs',?_,?_⟩
  · intro x y hxy
    apply hu
    intro p hp
    let u : S := ⟨p,hp⟩
    have hh := hxy (q u).poly (Finset.mem_image_of_mem (fun p => (q p).poly) (Finset.mem_attach _ u))
    simpa only [heq] using hh
  · intro p hp
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨q u,hn' u,he' u,rfl⟩

end SharpPeriods.Slots
