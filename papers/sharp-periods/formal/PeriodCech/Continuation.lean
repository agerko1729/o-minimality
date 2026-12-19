module

public import PeriodCech.Values
public import PeriodCycles.Branch

@[expose] public section

/-!
# Scalar continuation and preservation of the branch relation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Transport Boxes

namespace Values

variable {a b : ℕ} {X : Type} [TopologicalSpace X] (V : Values a X)
  {ι : Type*} {U : Set (RealSpace (b+a))} {l : RealSpace (b+a) → ι} {f : RealSpace (b+a) → ℂ}
  (hU : ∀ z ∈ U, suffix z ∈ V.used)

include hU in
/-- Scalar continuation on the ordinary fibers agrees with
continuation of a total Čech class. Neither class is required
to have trivial monodromy. -/
theorem continuation : V.ordinary.Continuation U l f ↔ V.total.Continuation U l f := by
  constructor
  · intro h y hy
    obtain ⟨c,hc⟩ := h y hy
    refine ⟨(V.equiv (hU y hy)).symm c,fun z γ hγ => ?_⟩
    have hp : ∀ i, suffix (γ i) ∈ V.used := fun i => hU _ (hγ i).1
    have hz : suffix z ∈ V.used := by simpa using hp 1
    obtain ⟨d,hd,he⟩ := hc z γ hγ
    refine ⟨(V.equiv hz).symm d,?_,(V.agrees_symm hz d).trans he⟩
    exact (V.realization.travels_symm V.dimension (γ.map continuous_suffix) hp _ _ c d).mpr hd
  intro h y hy
  obtain ⟨c,hc⟩ := h y hy
  refine ⟨V.equiv (hU y hy) c,fun z γ hγ => ?_⟩
  have hp : ∀ i, suffix (γ i) ∈ V.used := fun i => hU _ (hγ i).1
  have hz : suffix z ∈ V.used := by simpa using hp 1
  obtain ⟨d,hd,he⟩ := hc z γ hγ
  refine ⟨V.equiv hz d,?_,(V.agrees hz d).trans he⟩
  exact (V.realization.travels V.dimension (γ.map continuous_suffix) hp _ _ c d).mp hd

end Values

variable {a b m N r : ℕ} (Z : Branch b a m N r) (V : Values a Z.Space)
  (he : Z.pairing = V.ordinary) (hU : ∀ z ∈ Z.domain, suffix z ∈ V.used)

/-- The underlying relation, branch cuts, scalar function, and
output components do not change in the passage to the diagram. -/
def asDiagram : Diagram.Branch b a m N r where
  dimension := Z.dimension
  coordinates := Z.coordinates
  Label := Z.Label
  label := Z.label
  domain := Z.domain
  tests := Z.tests
  cuts := Z.cuts
  pairing := V.total
  out := Z.out
  scalar := Z.scalar
  continued := (V.continuation hU).mp (he ▸ Z.continued)

@[simp] theorem graph_eq : (asDiagram Z V he hU).graph = Z.graph := rfl
@[simp] theorem degree_eq : (asDiagram Z V he hU).degree = Z.degree := rfl
end SharpPeriods.Cech
