module

public import Speissegger.AnswerCells
public import Speissegger.Answer.Asymptotics
public import Speissegger.Answer.Identity
public import Speissegger.Correspondence.SubanalyticCells
public import Speissegger.Correspondence.JointCells

/-! # Checks of the supplementary course identifications -/

noncomputable section
open Set Filter Topology FirstOrder.Language.Structure Speissegger.Question
set_option autoImplicit false

-- This predicate in the common language reads the actual planar field.
-- The chart is the usual stereographic position, with no reflection.
example (X : Space → Space) (hX : AnalyticField X) :
    ∃ r : inputLanguage.Relations 4, ∀ z : Fin 4 → ℝ,
      RelMap r z ↔ fderiv ℝ position (liftPoint (z 0,z 1))
        (X (liftPoint (z 0,z 1))) = (z 2,z 3) := by
  let l (i : Fin 4) := (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ)
  let e := ((l 0).prod (l 1)).prod ((l 2).prod (l 3))
  refine ⟨Predicate.named _ ((Speissegger.adapted_identification X hX).1 4 e),fun z => ?_⟩
  change (z 0,z 1) ∈ univ ∧ planeField X (z 0,z 1) = (z 2,z 3) ↔ _
  simp [planeField]

-- Both directions are actual six-coordinate relations. In the backward
-- direction the default is assigned precisely where there is no predecessor.
example (d : germs → ℝ) (X : Space → Space) (T : Set Plane) (G : Set (Set Plane)) (w : Bool)
    (hX : AnalyticField X) (hA : Adapted X T G) :
    ∃ u v : (expansion d).Relations 6, ∀ z : Fin 6 → ℝ,
      let W := gates T w
      let C := interiors G
      let x := ((z 0,z 1),z 2)
      let y := ((z 3,z 4),z 5)
      (RelMap u z ↔ (nextOriented X W C x y ∨ ((¬∃ p, nextOriented X W C x p) ∧ y = 0))) ∧
      (RelMap v z ↔ (nextOriented X W C y x ∨ ((¬∃ p, nextOriented X W C p x) ∧ y = 0))) := by
  let l (i : Fin 6) := (ContinuousLinearMap.proj i : (Fin 6 → ℝ) →L[ℝ] ℝ)
  let e := (((l 0).prod (l 1)).prod (l 2)).prod (((l 3).prod (l 4)).prod (l 5))
  obtain ⟨hc,hs,_,hp⟩ := (Speissegger.adapted_identification X hX).2 T G hA w
  have he := (Speissegger.signed_identification X _ _ hX hc hs).1
  refine ⟨Predicate.named _ (hp d _ e).1,Predicate.named _ (hp d _ e).2,fun z => ⟨Iff.rfl,?_⟩⟩
  simp only [he]
  rfl

-- Each actual coordinate formula near the endpoint is represented by
-- an operation in the same language as the almost regular germs.
example : ∃ d : germs → ℝ, OMinimal (expansion d) ∧ ∀ f : ℝ → ℝ,
    (Composed f ∨ AlmostRegular f) →
    ∃ ε > 0, ∀ a ∈ Ioo 0 ε, ∃ u : (expansion d).Functions 1, ∀ z : Fin 1 → ℝ,
      funMap u z = if 0 < z 0 ∧ z 0 < a then f (z 0) else 0 := by
  classical
  obtain ⟨d,hd,ho⟩ := Speissegger.answer.2.2
  refine ⟨d,ho,fun f h => ?_⟩
  have hs : f ∈ germs := h.elim (fun h => .inl ((Speissegger.composition_identification.1 f).mpr h))
    (Speissegger.answer.2.1 f)
  obtain ⟨ε,hε,h⟩ := represented_of_mem hd hs
  refine ⟨ε,hε,fun a ha => ⟨Operation.unary _ (h a ha.1 (.inl ha.2)).1,fun x => ?_⟩⟩
  change (Ioo 0 a).indicator f (x 0) = _
  simp [Set.indicator]

-- Genuine cylindrical bands can have unbounded fibres.
example (I : Set ℝ) (a b : Option (ℝ → ℝ)) (hI : IsOpen I) (hO : I.OrdConnected)
    (hn : I.Nonempty) (ha : ∀ f, a = some f → ContinuousOn f I)
    (hb : ∀ f, b = some f → ContinuousOn f I)
    (hne : ∀ x ∈ I, (intervalAt a b x).Nonempty) : Nonempty (Plane ≃ₜ strip I a b) := by
  obtain ⟨e⟩ := (show openInterval I from ⟨hI,hO,hn⟩).homeo
  exact ⟨(e.prodCongr (Homeomorph.refl ℝ)).trans (Speissegger.Question.Interval.bandHomeo ha hb hne)⟩

#check Speissegger.course_identification
#print axioms Speissegger.course_identification
#print axioms Speissegger.cylindrical_identification
#check Speissegger.Question.course_at
#print axioms Speissegger.Question.course_at
#check Speissegger.course_2022
#print axioms Speissegger.course_2022
#print axioms Speissegger.leaf_identification
#print axioms Speissegger.signed_identification
#print axioms Speissegger.orientation_identification
#print axioms Speissegger.composition_identification
#print axioms Speissegger.adapted_identification
#print axioms Speissegger.Sphere.cell_complement
#print axioms Speissegger.Sphere.intrinsic_progression
#print axioms Speissegger.Sphere.subanalytic_progression
#print axioms Speissegger.Question.expansion_of_littleO
#print axioms Speissegger.Question.almost_regular_id
