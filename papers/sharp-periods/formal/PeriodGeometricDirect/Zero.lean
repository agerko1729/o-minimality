module

public import PeriodGeometricDirect.Horizontal

@[expose] public section

/-!
# Realization of an identically vanishing cohomology group in rank zero
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricDirect

open GeometricPeriods FreeConnection
open scoped Schemes

variable {K : Type} [CommRing K] [Algebra ℂ K]
  {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))

def emptyConnection (K : Type) [CommRing K] [Algebra ℂ K] : FormalConnection.Flat K (Fin 0 → K) where
  apply := 0
  leibniz _ _ _ := Subsingleton.elim _ _
  bracket _ _ _ _ _ := Subsingleton.elim _ _

theorem zero_arithmetic : FreeConnection.Arithmetic D (emptyConnection K) := by
  intro L _ _ _ _ _ m _ _ _ T _ hz hc
  refine ⟨0,LinearEquiv.refl _ _,Subring.closure (↑(∅ : Finset L)),⟨∅,rfl⟩,?_⟩
  exact Eventually.of_forall fun _ _ _ => ⟨1,fun a => a.elim0⟩

variable [IsDomain K] [Smooth (Schemes.affine K).hom] (P : Pair (Schemes.affine K))

include D in
theorem zero_image (h : ∀ x, Subsingleton (P.cycles x)) :
    ∃ E : Image P, GeometricPeriods.arithmetic E := by
  have := h
  let e (x) : P.cycles x ≃ₗ[ℂ] (Fin 0 → ℂ) := LinearEquiv.ofSubsingleton _ _
  have he : Model.Basis P D (emptyConnection K) e := by
    intro x b
    obtain ⟨c,O,hc,ho,hx,_,ht⟩ := GeometricDiagram.local_cycles P.space P.degree P.stable
      (RelativeBetti.contracts_scheme _) x b
    exact ⟨c,O,hc,ho.mem_nhds hx,fun _ _ _ _ i => i.elim0,ht⟩
  exact ⟨he.image n,(zero_arithmetic D).global⟩

end SharpPeriods.GeometricDirect
