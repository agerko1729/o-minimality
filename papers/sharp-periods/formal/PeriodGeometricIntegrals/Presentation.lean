module

public import PeriodGeometricIntegrals.Complete

@[expose] public section

/-!
# Existence of a finite supplied diagram for any relative algebraic cocycle
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (B : Rings K G)
variable (S : Emb K) (E : B.Presentation) (k : ℕ)

variable (w : B.rel.Z)

def code : Hartshorne.Realization.Representatives (algebras B) :=
  ((algebras B).representatives (forms B w.val)).choose

theorem represents : (algebras B).Represents (forms B w.val) (code B w) :=
  ((algebras B).representatives (forms B w.val)).choose_spec

variable [Nontrivial K]
abbrev presentation : Hartshorne.Presentation S.dim where
  shape := G
  bundle := (layout B S E).bundle
  degree := k
  size := (layout B S E).size k
  geometry := (layout B S E).geometry (constant B) (cancel B) k
  used := univ
  valid := Subset.rfl
  base := K
  algebra := algebras B
  realization := realization B S E
  form := forms B w.val
  closed := closed B k w
  code := code B w
  represents := represents B w

theorem bounded : ∃ d, ∀ N, d ≤ N → (presentation B S E k w).Bounded N :=
  (presentation B S E k w).bounds ((layout B S E).semialgebraic (constant B))

end SharpPeriods.GeometricIntegrals
