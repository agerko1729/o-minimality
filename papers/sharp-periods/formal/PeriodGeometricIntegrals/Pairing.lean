module

public import PeriodGeometricIntegrals.Chain

@[expose] public section

/-!
# The period pairing factors through explicit completed algebraic forms
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (B : Rings K G)
variable (S : Emb K) (E : B.Presentation) (k : ℕ)

open Cycles Cycles.Chains
variable {x : Pt K} {D : Rings ℂ G} (g : AlgebraicBundleBase.Morphism x B D.abs)
  (F : D.Presentation) (i : G.Node) (n : ℕ)

variable [Nontrivial K] (v : B.H k) (w : B.rel.Z) (e : B.rel.cls w = v.val)

omit [Nontrivial K] in
theorem mark_project (u : AlgebraicBundleBase.Morphism x B D) (z : D.space.cycles k) :
    mark B S E k x (u.place.betti k (D.space.classOf k z)) =
      ((layout B S E).bundle.fiber (S.store x)).project k ((project B S E u).cycleMap k z) := by
  rw [mark_eq, show D.space.classOf k z = D.space.identify k (D.space.project k z) from rfl,
    Diagram.System.Morphism.betti_apply, Equiv.symm_apply_apply, ← Diagram.System.Morphism.classes_comp]
  rfl

include e in
theorem computes (a : D.space.Betti k) :
    (presentation B S E k w).pairing.value (S.store x) (mark B S E k x (g.place.betti k a)) =
      D.pair F k (g.coho k v) a := by
  obtain ⟨z,rfl,hz⟩ := representative D F k a
  let P := presentation B S E k w
  let y := (project B S E g).cycleMap k z
  have h : (layout B S E).coords.Tame (S.store x) y.val := mapped_tame B S E g F _ hz
  have hh : mark B S E k x (g.place.betti k (D.space.classOf k z)) = _ := mark_project B S E k g z
  rw [hh]
  refine (P.evaluates (mem_univ _) y h).trans ((read_chain B S E k g F w _ hz).trans ?_)
  change _ = D.read F k (g.rel.h v.val) (D.space.classOf k z)
  rw [← e, g.rel.cls]
  exact (GeometricEvaluation.integrates D F k (g.rel.z w) z hz).symm

end SharpPeriods.GeometricIntegrals
