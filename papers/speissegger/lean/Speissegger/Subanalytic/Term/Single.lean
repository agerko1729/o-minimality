module

public import Speissegger.Subanalytic.Term.Finite

/-!
# Single expressions using total division

The permitted arithmetic gives the indicator of a strict sign condition
or an equality. This allows gluing expressions on finite covers.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


namespace Terms

variable {f g : E → ℝ} {S T : Set E}

theorem Expression.sub (hf : Expression f) (hg : Expression g) : Expression (f-g) := by
  convert hf.add ((Expression.const (-1)).mul hg) using 1
  ext x
  simp [sub_eq_add_neg]

theorem Expression.abs (hf : Expression f) : Expression (fun x => |f x|) := by
  simpa using Expression.power 1 hf

theorem Basic.test (h : Basic S) : Expression (S.indicator 1) := by
  classical
  induction h with
  | full =>
    convert (Expression.const 1 (E := E)) using 1
    ext x
    simp
  | @pos f hf =>
    convert (hf.add hf.abs).div ((Expression.const 2).mul hf) using 1
    ext x
    by_cases hx : 0 < f x
    · rw [indicator_of_mem (show x ∈ {x | 0 < f x} from hx)]
      change 1 = (f x + |f x|) / (2 * f x)
      rw [abs_of_pos hx,← two_mul,div_self (mul_ne_zero two_ne_zero hx.ne')]
    · rw [indicator_of_notMem (show x ∉ {x | 0 < f x} from hx)]
      change 0 = (f x + |f x|) / (2 * f x)
      simp [abs_of_nonpos (le_of_not_gt hx)]
  | @zero f hf =>
    convert (Expression.const 1).sub (hf.div hf) using 1
    ext x
    by_cases hx : f x = 0 <;> simp [Set.indicator,hx]
  | @inter S T _ _ hs ht =>
    convert hs.mul ht using 1
    ext x
    by_cases hx : x ∈ S <;> by_cases hy : x ∈ T <;> simp [Set.indicator,hx,hy]

open Classical in
theorem Basic.glue (h : Basic S) (hf : Expression f) (hg : Expression g) :
    Expression (fun x => if x ∈ S then f x else g x) := by
  convert ((h.test.mul (hf.sub hg)).add hg) using 1
  ext x
  by_cases hx : x ∈ S <;> simp [hx]

theorem Piecewise.expression (h : Piecewise f) : Expression f := by
  classical
  obtain ⟨t,hcov,ht⟩ := h
  have hh : ∀ s : Finset (Set E), s ⊆ t →
      ∃ g, Expression g ∧ ∀ T ∈ s, EqOn f g T := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨_,.const 0,by simp⟩
    | @insert T s _ ih =>
      intro hs
      obtain ⟨b,hb,he⟩ := ih ((Finset.subset_insert _ _).trans hs)
      obtain ⟨hT,a,ha,hk⟩ := ht T (hs (Finset.mem_insert_self _ _))
      refine ⟨_,hT.glue ha hb,?_⟩
      intro U hu x hx
      by_cases h' : x ∈ T
      · simpa [h'] using hk h'
      have hu' : U ∈ s := (Finset.mem_insert.mp hu).resolve_left (fun h => h' (h ▸ hx))
      simpa [h'] using he U hu' hx
  obtain ⟨g,hg,he⟩ := hh t Finset.Subset.rfl
  have hv : f = g := funext fun x => by
    obtain ⟨T,hT,hx⟩ := hcov x
    exact he T hT hx
  rwa [hv]

theorem QuantifierFree.test (h : QuantifierFree S) : Expression (S.indicator 1) := by
  classical
  obtain ⟨t,rfl,ht⟩ := h
  induction t using Finset.induction_on with
  | empty => simpa using (Expression.const 0 (E := E))
  | @insert T s _ ih =>
    have hT := ht T (Finset.mem_insert_self T s)
    have hf := ih fun S hS => ht S (Finset.mem_insert_of_mem hS)
    convert hT.glue (Expression.const 1) hf using 1
    ext x
    by_cases hx : x ∈ T <;> simp [Set.indicator,hx]

end Terms

theorem Compatible.test {S : Set E} (h : Compatible S) : Terms.Expression (S.indicator 1) :=
  h.eliminate.test

theorem Respects.expression {f : E → ℝ} (h : Respects f) : Terms.Expression f :=
  h.piecewise.expression

end Speissegger.Subanalytic
