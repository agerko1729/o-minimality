module

public import Speissegger.QuestionCourse
public import Speissegger.AnswerAdapted
public import Speissegger.Answer

/-! # The joint course statement in ordinary plane coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


theorem represented_of_mem {d : germs → ℝ} (hd : ∀ f, 0 < d f)
    {f : ℝ → ℝ} (hf : f ∈ germs) : represented d f := by
  let g : germs := ⟨f,hf⟩
  refine ⟨d g,hd g,fun a ha hs => ?_⟩
  have he : allowed d g a := ⟨ha,hs⟩
  exact ⟨⟨g,a,he,rfl⟩,fun _ e => .inr ⟨g,a,e,he,rfl⟩⟩

end Speissegger.Question

namespace Speissegger
set_option autoImplicit false

theorem Question.course_at {d : Question.germs → ℝ}
    (hd : ∀ f, 0 < d f) (ho : Question.OMinimal (Question.expansion d)) : Question.CourseAt d := by
  refine ⟨hd,ho,fun f h => Question.represented_of_mem hd (answer.2.1 f h),fun X hX => ?_⟩
  obtain ⟨hV,h⟩ := adapted_identification X hX
  refine ⟨hV,fun T G ha w => ?_⟩
  obtain ⟨hc,_,he,hp⟩ := h T G ha w
  let W := Question.gates T w
  let C := Question.interiors G
  let F := Sphere.forward X W C
  let B := Sphere.forward (-X) W C
  have hf : Question.graph univ F = Question.orientedGraph X W C :=
    (he.trans (Question.forward_eq hX hc)).symm
  have hb : Question.graph univ B = Question.backwardGraph X W C :=
    ((Question.backward_eq hX).trans (Question.forward_eq hX.neg hc)).symm
  refine ⟨F,B,hf,hb,?_,?_⟩
  · intro k e
    rw [hf,hb]
    exact hp d k e
  intro ξ η b f h
  rcases h with h | h
  · exact Question.represented_of_mem hd (.inl (h.correspondence hX hc (hf.trans he)))
  exact Question.represented_of_mem hd
    (.inl (h.correspondence hX.neg hc (hb.trans (Question.backward_eq hX))))

theorem course_2022 : Question.Course := by
  obtain ⟨d,hd,ho⟩ := answer.2.2
  exact ⟨d,Question.course_at hd ho⟩

end Speissegger
