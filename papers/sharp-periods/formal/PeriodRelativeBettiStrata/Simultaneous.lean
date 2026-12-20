module

public import PeriodRelativeBettiStrata.Climb

@[expose] public section

/-!
# Parametric ambient isotopy on algebraic strata of the base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set unitInterval Motion
open scoped Classical AffineRings

variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem dimension_zero (s : Finset (vars R 0)) : ∃ T, Controls T s := by
  let c (p : vars R 0) := MvPolynomial.eval 0 p
  have he (x : Pt R) (v : Space 0) (p : vars R 0) : chart x v p = x (c p) := by
    have eq := MvPolynomial.map_eval x.toRingHom 0 p
    rw [Subsingleton.elim (x.toRingHom ∘ (0 : Fin 0 → R)) v] at eq
    exact (chart_eq x v p).trans eq.symm
  refine ⟨s.image c,fun _ _ a _ ha => ⟨Action.id,fun _ => rfl,fun b t z p hp => ?_⟩⟩
  rw [he,he]
  exact ha _ _ _ (Finset.mem_image_of_mem _ hp)

variable [Algebra.FiniteType ℂ R] {m : ℕ}

theorem successor (h : ∀ s : Finset (vars R m), ∃ T, Controls T s)
    (s : Finset (vars R (m+1))) : ∃ T, Controls T s := by
  obtain ⟨V,hV⟩ := directions (m := m) s MvPolynomial.totalDegree
  choose T hT using fun w u => h (cuts w u)
  let S := s.biUnion (profile V) ∪ s.powerset.biUnion (fun w => V.biUnion (T w))
  refine ⟨S,fun B _ a ha hs => ?_⟩
  cases isEmpty_or_nonempty B with
  | inl h => exact ⟨Action.id,fun _ => rfl,fun b => isEmptyElim b⟩
  | inr h =>
    let q : B × I := (Classical.choice h,0)
    let w := s.filter fun p => spec (a q) p ≠ 0
    obtain ⟨u,hu,h₀,hd⟩ := hV (spec (a q)) (fun p _ => spec_degree _ p)
    have hP (p) (hp : p ∈ s) (r : B × I) : Same (profile V p) (a q) (a r) :=
      (hs q r).mono fun _ he => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,hp,he⟩)
    have ht : T w u ⊆ S := fun _ hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨w,Finset.mem_powerset.mpr (Finset.filter_subset _ _),Finset.mem_biUnion.mpr ⟨u,hu,hz⟩⟩)
    obtain ⟨F,hF⟩ := hT w u B a ha (fun x y => (hs x y).mono ht)
    obtain ⟨G,hG⟩ := climb w u h₀ a F ha hF (fun p => (spec (a q) p).totalDegree)
      (fun p hp r => (profile_degree (hP p (Finset.mem_filter.mp hp).1 r)).symm)
      (fun p hp r => ((profile_direction (hP p (Finset.mem_filter.mp hp).1 r) hu).not).mp
        (hd p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2))
    refine ⟨G,hG.1,fun b t z p hp => ?_⟩
    by_cases e : spec (a q) p = 0
    · have hz (r : B × I) := (profile_zero (hP p hp r)).mp e
      simp only [chart_eq,hz,map_zero]
    · exact hG.2 b t z p (Finset.mem_filter.mpr ⟨hp,e⟩)

/-- A single finite list of algebraic tests on the base works for
all homotopies whose images lie in a common zero pattern. Every
fiber label, including an identically vanishing specialization,
is preserved separately. -/
theorem simultaneous (m : ℕ) (s : Finset (vars R m)) : ∃ T, Controls T s := by
  induction m with
  | zero => exact dimension_zero s
  | succ m ih => exact successor ih s

end SharpPeriods.RelativeBetti.Strata
