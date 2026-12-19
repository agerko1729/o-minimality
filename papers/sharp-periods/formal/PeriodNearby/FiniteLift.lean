module

public import PeriodNearby.Morphisms

@[expose] public section

/-!
# Finite lifts stable modulo the submodule of a differential extension
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Nearby

open scoped BigOperators

open SharpPeriods.Lattice Submodule Function

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

theorem finite_lift {f : M →ₗ[R] N} (hf : Surjective f) {Q : Submodule R N} (hq : Q.FG) :
    ∃ L : Submodule R M, L.FG ∧ L.map f = Q := by
  obtain ⟨j,x,h⟩ := fg_iff_exists_fin_generating_family.mp hq
  choose y hy using fun i => hf (x i)
  refine ⟨span R (Set.range y),fg_span (Set.finite_range _),?_⟩
  rw [map_span,← Set.range_comp,show f ∘ y = x from funext hy,h]

/-- No chosen splitting or basis is needed for the extension. -/
def Leibniz (E : EulerOp R M) := ∀ c : R, ∀ x : M, ∃ d : R, E.op (c • x) = d • x + c • E.op x

theorem finite_error {E : EulerOp R M} {D : EulerOp R N} {f : M →ₗ[R] N}
    (h : Morphism E D f) (he : Leibniz E) {L : Submodule R M} (hL : L.FG)
    (hQ : D.Stable (L.map f)) :
    ∃ U : Submodule R M, U.FG ∧ U ≤ f.ker ∧ Set.MapsTo E.op L (↑(L ⊔ U) : Set M) := by
  obtain ⟨j,x,hx⟩ := fg_iff_exists_fin_generating_family.mp hL
  have hm (i : Fin j) : x i ∈ L := hx ▸ subset_span (Set.mem_range_self i)
  have ht (i : Fin j) : ∃ y ∈ L, f y = f (E.op (x i)) := by
    rw [h.op]
    exact hQ ⟨_,hm i,rfl⟩
  choose y hy hxy using ht
  let z i := E.op (x i) - y i
  let U := span R (Set.range z)
  refine ⟨U,fg_span (Set.finite_range _),span_le.mpr ?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    change f (E.op (x i) - y i) = 0
    rw [map_sub,hxy,sub_self]
  intro a ha
  rw [← hx] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    rw [show E.op (x i) = y i + z i by unfold z; abel]
    exact add_mem_sup (hy i) (subset_span (Set.mem_range_self i))
  | zero => rw [map_zero]; exact (L ⊔ U).zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact (L ⊔ U).add_mem ha hb
  | smul c a ha hev =>
    obtain ⟨d,hd⟩ := he c a
    rw [hd]
    have hm : a ∈ L ⊔ U := (show L ≤ L ⊔ U from le_sup_left) (hx ▸ ha)
    exact (L ⊔ U).add_mem ((L ⊔ U).smul_mem _ hm) ((L ⊔ U).smul_mem _ hev)

end SharpPeriods.Nearby
