module

public import Speissegger.Answer.Sphere
public import Speissegger.Answer.Quadratic

/-!
# Simultaneous o-minimality for the two classes of Speissegger germs

The statement of the last theorem, including the definitions of the
language and of o-minimality, depends on Mathlib alone.
-/

@[expose] public section
noncomputable section
open Set Filter Function Topology Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Question

set_option autoImplicit false

theorem germ_definable (f : germs) : ∃ δ > 0, DefMap sourceAtoms (Ioo 0 δ) f.val := by
  rcases f.property with h | ⟨C,G,s,h⟩
  · exact h.definable
  exact h.definable

lemma allowed.definable {d : germs → ℝ} {f : germs} {a : ℝ} (h : allowed d f a)
    (hd : 0 < d f) (hf : DefMap sourceAtoms (Ioo 0 (d f)) f.val) :
    DefMap sourceAtoms (Ioo 0 a) f.val ∧ DefMap sourceAtoms univ ((Ioo 0 a).indicator f.val) := by
  let R : Named.Representative germs d :=
    ⟨f,a,h.1,h.2,Ioo 0 a,Subset.rfl,Ioo_subset_Icc_self⟩
  have he (x) (hx : x ∈ Ioo 0 a) : R.value x = f.val x := by
    simp only [R,Named.Representative.value,ite_eq_right hx.1.ne']
  refine ⟨(R.definable hd hf).congr he,(R.total_definable hd hf).congr ?_⟩
  intro x _
  change (Ioo 0 a).indicator R.value x = (Ioo 0 a).indicator f.val x
  by_cases hx : x ∈ Ioo 0 a
  · rw [indicator_of_mem hx,indicator_of_mem hx,he x hx]
  rw [indicator_of_notMem hx,indicator_of_notMem hx]

theorem simultaneous :
    ∃ d : germs → ℝ, (∀ f, 0 < d f) ∧
      (∀ f ∈ functions d, DefMap sourceAtoms univ f) ∧
      (∀ k S, S ∈ predicates d k → Definable sourceAtoms S) := by
  choose d hd hf using germ_definable
  refine ⟨d,hd,?_,?_⟩
  · rintro _ ⟨f,a,h,rfl⟩
    exact (h.definable (hd f) (hf f)).2
  rintro k S ((h | ⟨X,W,C,e,hX,hC,rfl⟩) | ⟨f,a,e,h,rfl⟩)
  · exact fields_definable k S h
  · exact (forward_definable hX hC).pull e
  exact (h.definable (hd f) (hf f)).1.graph.pull e

theorem interpretation :
    ∃ d : germs → ℝ, (∀ f, 0 < d f) ∧ Interprets sourceAtoms (expansion d) := by
  obtain ⟨d,hd,hf,hp⟩ := simultaneous
  exact ⟨d,hd,interprets hf hp⟩

end Speissegger.Question

namespace Speissegger

set_option autoImplicit false

theorem answer : Question.Conjecture := by
  obtain ⟨d,hd,h⟩ := Question.interpretation
  exact ⟨fun _ _ _ hX hC => Question.forward_unique hX hC,
    fun _ h => h.germ,d,hd,Question.minimal h⟩

end Speissegger
