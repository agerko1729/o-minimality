module

public import PeriodGeometricSingle.Class
public import PeriodAlgebraicBundleCut

@[expose] public section

/-!
# Functoriality of specialization on diagram cycles
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.GeometricSingle

open AlgebraicBundleDiagram AlgebraicBundleSheet Hyperdescent.Single
open Diagram.System Cycles.Chains
open scoped AffineRings Schemes

open GeometricEvaluation
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} {A : Rings K G}
  {L : Type} [CommRing L] [Algebra ℂ L] {p : K →ₐ[ℂ] L} {B : Rings L G}
  (v : AlgebraicBundleBase.Morphism p A B) (u : Pt L)

variable {T : Rings ℂ G} (w : AlgebraicBundleBase.Morphism u B T)

theorem placed (k : ℕ) (z : T.space.Betti k) :
    (v.comp w).place.betti k z = (v.fiber u).betti k (w.place.betti k z) := by
  obtain ⟨c,rfl⟩ := Evaluation.onto T.space k z
  change (A.bundle.fiber (u.comp p)).classOf k _ = (A.bundle.fiber (u.comp p)).classOf k _
  apply congrArg
  apply Subtype.ext
  funext n i
  change mapping ((v.comp w).place.map i) n _ = mapping ((v.fiber u).map i) n (mapping (w.place.map i) n _)
  rw [← mapping_comp]
  rfl

end SharpPeriods.GeometricSingle
