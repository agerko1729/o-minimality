module

public import PeriodRelativeBettiResolve.Model
public import PeriodDiagramHomology.Compare

@[expose] public section

/-!
# Isomorphisms of pairs and linear comparison of diagram classes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open Set CategoryTheory Cycles.Chains Cycles.Transport

variable {G : Diagram.Shape} {L : Diagram.System G} {X Y : TopCat.{0}}
  {A : Set X} {B : Set Y} {p : ∀ i, C(L.X i,X)} {k : ℕ} (h : Resolves L A p k)

namespace Resolves

def linear : L.Betti k ≃ₗ[ℂ] H A k := Computes.equiv h

theorem linear_apply (v : L.H k) : h.linear (L.identify k v) = h.classes v := by
  obtain ⟨x,rfl⟩ := L.project_surjective k v
  rfl

include h in
theorem retarget (e : pair A ≅ pair B) (q : ∀ i, C(L.X i,Y))
    (he : ∀ i x, q i x = underlying e.hom (p i x)) : Resolves L B q k := by
  let E := ((forget (ModuleCat ℂ)).mapIso ((Cycles.Transport.singular k).mapIso e)).toEquiv
  have key (x) : project L q k x = mapping (underlying e.hom) k (project L p k x) := by
    change (∑ i, mapping _ k (x k i)) = mapping _ _ (∑ i, mapping _ k (x k i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mapping_comp,show q i = (underlying e.hom).comp (p i) from ContinuousMap.ext (he i)]
  have read (x) (v) (hv : Represents A k (project L p k x) v) : Represents B k (project L q k x) (E v) := by
    rw [key]
    exact hv.map e.hom
  have he₀ : E 0 = 0 := map_zero ((Cycles.Transport.singular k).map e.hom).hom
  refine ⟨fun {x} hx => (read x _ (h.represents ⟨x,hx⟩)).isCycle,fun {x} hx => ?_,fun {x} hx hz => ?_,fun v => ?_⟩
  · have h₀ : Represents A k (project L p k x) 0 := (h.boundary hx).trans (map_zero _).symm
    exact (read x 0 h₀).trans (by rw [he₀,map_zero])
  · let u := h.classes (L.project k ⟨x,hx⟩)
    have hu : Represents A k (project L p k x) u := h.represents ⟨x,hx⟩
    have eq : E u = E 0 := image_injective B k ((read x u hu).symm.trans (hz.trans (by rw [he₀,map_zero])))
    exact h.kernel hx (hu.trans (by rw [E.injective eq,map_zero]))
  obtain ⟨x,hx,hu⟩ := h.onto (E.symm v)
  exact ⟨x,hx,E.apply_symm_apply v ▸ read x _ hu⟩

end Resolves

end SharpPeriods.Hyperdescent.Pair
