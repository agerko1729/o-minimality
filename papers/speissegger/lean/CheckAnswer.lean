module

public import Speissegger.Answer

/-! # Semantic checks on the independent language -/

noncomputable section
open Set Filter Topology FirstOrder.Language.Structure Speissegger.Question
set_option autoImplicit false

-- Each allowed interval is named by an actual graph predicate and an
-- operation. Both use the original function throughout the interval.
example (d : germs → ℝ) (f : germs) (a : ℝ) (h : allowed d f a) :
    (∃ r : (expansion d).Relations 2, ∀ x : Fin 2 → ℝ,
      RelMap r x ↔ (0 < x 0 ∧ x 0 < a) ∧ f.val (x 0) = x 1) ∧
    (∃ u : (expansion d).Functions 1, ∀ x : Fin 1 → ℝ,
      funMap u x = if 0 < x 0 ∧ x 0 < a then f.val (x 0) else 0) := by
  classical
  let e := (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.proj 1)
  constructor
  · exact ⟨Predicate.named _ (.inr ⟨f,a,e,h,rfl⟩),fun _ => Iff.rfl⟩
  refine ⟨Operation.unary _ ⟨f,a,h,rfl⟩,fun x => ?_⟩
  change (Ioo 0 a).indicator f.val (x 0) = _
  simp [Set.indicator]

-- A six-coordinate predicate has the whole default-valued forward
-- graph. Zero is distinct from every point of the round sphere.
example (d : germs → ℝ) (X : Space → Space) (W : Set Space) (C : Set (Set Space))
    (hX : AnalyticField X) (hC : Sections W C) :
    0 ∉ sphere ∧ ∃ r : (expansion d).Relations 6, ∀ z : Fin 6 → ℝ,
      let x := ((z 0,z 1),z 2)
      let y := ((z 3,z 4),z 5)
      RelMap r z ↔ (next X W C x y ∨ ((¬ ∃ p, next X W C x p) ∧ y = 0)) := by
  let l (i : Fin 6) := (ContinuousLinearMap.proj i : (Fin 6 → ℝ) →L[ℝ] ℝ)
  let e := (((l 0).prod (l 1)).prod (l 2)).prod (((l 3).prod (l 4)).prod (l 5))
  exact ⟨by simp [sphere,dot],Predicate.named _ (.inl (.inr ⟨X,W,C,e,hX,hC,rfl⟩)),fun _ => Iff.rfl⟩

-- The leading rate can be arbitrary. No negative-logarithm image
-- condition is imposed on the functions the language names.
example (f : ℝ → ℝ) (s : DulacSeries) (C : ℝ) (G : ℂ → ℂ)
    (hC : 0 < C)
    (hG : DifferentiableOn ℂ G ((fun w : ℂ => w + C * (1+w).sqrt) '' {w | 0 < w.re}))
    (hr : ∀ᶠ t : ℝ in atTop, G t = (f (Real.exp (-t)) : ℂ))
    (he : ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ z ∈ quadratic C, R ≤ z.re →
      ‖G z - ∑ k ∈ Finset.range (n+1), (s.polynomial k).eval₂ (algebraMap ℝ ℂ) z *
        Complex.exp ((-s.exponent k : ℝ) * z)‖ ≤ ε * Real.exp (-s.exponent n * z.re)) :
    f ∈ germs := Or.inr ⟨C,G,s,hC,hG,hr,he⟩

-- The radii work for every parameter set and every first-order unary
-- formula. The pieces are ordinary points and open intervals or rays.
example : ∃ d : germs → ℝ, (∀ f, 0 < d f) ∧ ∀ A S : Set ℝ, A.Definable₁ (expansion d) S →
    ∃ (n : ℕ) (P : Fin n → Set ℝ), S = (⋃ i, P i) ∧ ∀ i,
      (∃ a, P i = {a}) ∨ (∃ a b, P i = Ioo a b) ∨
      (∃ a, P i = Ioi a) ∨ (∃ b, P i = Iio b) ∨ P i = univ := by
  obtain ⟨d,hd,h⟩ := Speissegger.answer.2.2
  refine ⟨d,hd,fun A S hS => ?_⟩
  obtain ⟨n,P,he,hp⟩ := h A S hS
  refine ⟨n,P,he,fun i => ?_⟩
  simpa only [PointOrInterval,or_left_comm,or_comm,or_assoc] using hp i

#check Speissegger.answer
#print axioms Speissegger.answer
