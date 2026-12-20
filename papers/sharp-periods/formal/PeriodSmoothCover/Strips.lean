module

public import PeriodSmoothCover.Projection
public import PeriodSmoothCover.Open

@[expose] public section

/-!
# Finite lifting for sequences approaching a singular point along a coordinate face
-/

noncomputable section

open Set Filter Function MvPolynomial
open scoped Classical Topology SharpPeriods.AffineRings

namespace SharpPeriods.SmoothCover

open AlgebraicChart
variable {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ} (π : Poly n →ₐ[ℂ] A)
  (hπ : Surjective π) (s : Finset (Poly n)) (hs : Ideal.span (s : Set (Poly n)) = RingHom.ker π.toRingHom)

def product := ∏ a ∈ s, a
def vector (a : Point A) : Vec n := fun i => a (π (X i))

theorem agrees (a : Point A) : aeval (vector π a) = a.comp π :=
  MvPolynomial.algHom_ext fun i => aeval_X _ i

theorem compatible {m : ℕ} (V : Affine n m) (J : Finset (Fin n)) {p : Vec (n+m)}
    (hp : p ∈ V.part) (hj : J ⊆ support (V.u p)) : Face.Matches V J (V.u p) p := by
  refine ⟨hp,funext fun i => ?_⟩
  by_cases h : i ∈ J
  · simp [Face.mask,h,(Finset.mem_filter.mp (hj h)).2]
  · simp [Face.mask,h]

variable (C : Alteration.Chart (Alteration.pol (product s))) (J : Finset (Fin n))

include hπ hs in
theorem strip : ∃ T : Finset (Chart A), ∀ (x : ℕ → Point A) (a : Point A)
    (y : ℕ → Vec (n+C.a)) (p : Vec (n+C.a)), Tendsto y atTop (𝓝 p) →
    p ∈ C.V.part → evaluate C.π p = vector π a →
    (∀ i, y i ∈ C.V.part ∧ evaluate C.π (y i) = vector π (x i) ∧ support (C.V.u (y i)) = J) →
      ∃ L ∈ T, L.Lifts x a := by
  obtain ⟨T,h⟩ := principal_opens π hπ s hs (proj C J)
  refine ⟨T,fun x a y p hy hp ep ey => ?_⟩
  have hj : J ⊆ support (C.V.u p) := by
    intro i hi
    have e (j) : C.V.u (y j) i = 0 := (Finset.mem_filter.mp (show i ∈ support _ from (ey j).2.2.symm ▸ hi)).2
    have ht := ((C.V.u_continuous i).tendsto p).comp hy
    simp only [comp_def,e] at ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,tendsto_nhds_unique ht tendsto_const_nhds⟩
  obtain ⟨z,hz⟩ := Face.exists_point _ _ (compatible C.V J hp hj)
  choose w hw using fun i => Face.exists_point _ _ (compatible C.V J (ey i).1 (ey i).2.2.symm.subset)
  have hl := Face.lim C.V J (((continuous_pi C.V.u_continuous).tendsto p).comp hy) hy
    (Eventually.of_forall hw) hz
  refine h x a w z hl (by rw [projected C J hz,ep,agrees]) (fun i => by rw [projected C J (hw i),(ey i).2.1,agrees]) ?_
  intro q hq
  have hv : π q = 0 := show q ∈ RingHom.ker π.toRingHom from hs ▸ Ideal.subset_span hq
  apply at_limit C J hp hj hz (Finset.dvd_prod_of_mem (fun a => a) hq)
  apply hy.frequently
  refine (Eventually.of_forall fun i => ⟨(ey i).1,(ey i).2.2,?_⟩).frequently
  rw [(ey i).2.1]
  change aeval (vector π (x i)) q = 0
  rw [agrees,AlgHom.comp_apply,hv,map_zero]

end SharpPeriods.SmoothCover
