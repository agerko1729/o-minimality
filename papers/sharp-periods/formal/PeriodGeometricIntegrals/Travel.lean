module

public import PeriodGeometricIntegrals.Store

@[expose] public section

/-!
# Transport of relative diagram classes along the stored path
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (B : Rings K G)
variable (S : Emb K) (E : B.Presentation) (k : ℕ)

open Diagram.System
variable {x y : Pt K} (γ : Path x y)

abbrev mark (x : Pt K) (b : GeometricDiagram.cycles B k x) :=
  (((layout B S E).bundle.fiber (S.store x)).identify k).symm ((fiber B S E x).betti k b)

theorem mark_eq (x : Pt K) (b : GeometricDiagram.cycles B k x) :
    mark B S E k x b = (fiber B S E x).classes k (((B.bundle.fiber x).identify k).symm b) := by
  apply (((layout B S E).bundle.fiber (S.store x)).identify k).injective
  rw [mark,Equiv.apply_symm_apply,← Morphism.betti_apply, Equiv.apply_symm_apply]

theorem travels {b : GeometricDiagram.cycles B k x} {c : GeometricDiagram.cycles B k y}
    (h : GeometricDiagram.Travel B k γ b c) :
    (layout B S E).bundle.Travels (γ.map S.continuous_store) k (mark B S E k x b) (mark B S E k y c) := by
  obtain ⟨p,e⟩ := h
  refine ⟨(layout B S E).joint _,?_⟩
  rw [mark_eq,mark_eq,← Morphism.classes_comp,← Morphism.classes_comp]
  have he := congrArg ((family B S E γ).classes k) e
  rw [← Morphism.classes_comp,← Morphism.classes_comp] at he
  exact he

end SharpPeriods.GeometricIntegrals
