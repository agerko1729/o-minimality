module

public import PeriodGeometricPeriods.Branches
public import PeriodHodgeDecomposition
public import PeriodDiagramKatz
public import PeriodSpecializationCategory

@[expose] public section

/-!
# Polarization, nearby cycles and arithmetic criteria for period graphs
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricPeriods

open AlgebraicBundle
open scoped Schemes

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)
open SharpLN.LN
variable {k v : ℕ}

namespace Image

/-- Graded polarizability of a smooth mixed variation. -/
def Graded := ∃ (l : ℕ) (d : Fin l → ℕ) (B : HodgeBundles.Bifiltered D.F d),
  Nonempty (Hodge.Decomposition.Graded D.identify B)

theorem quasi (h : D.Graded) : Quasi D.F := by
  obtain ⟨_,_,_,⟨Q⟩⟩ := h
  exact Q.quasi P.lattice

theorem rational (hr : RegularSingular D.F) (hg : D.Graded) : Rational D.F :=
  RegularSingular.rational _ hr (D.quasi hg)

/-- The alternatives refer only to the differential module. -/
def Admissible := Rational D.F ∨ WeylKatz.Bundle.Global D.F

theorem graded (hr : RegularSingular D.F) (hg : D.Graded) : D.Admissible := .inl (D.rational hr hg)

theorem specialization {G : SpecializationCategory.Family} (h : SpecializationCategory.Operations G)
    (hf : SpecializationCategory.Supported G D.F) : D.Admissible :=
  .inl (hf.rational h)

theorem diagrams (h : DiagramKatz.Geometric D.F) : D.Admissible := .inr (DiagramKatz.Geometric.global D.F h)

theorem frames (h : D.Admissible) : DefinableFrames D.F :=
  h.elim (Rational.frames _) (WeylKatz.Bundle.Global.frames _)

variable {U : Locus.Domain S k} {a : Reading P k v} {f : RealSpace k → Hodge.Vec v}

theorem graph (h : D.Admissible) (ha : D.Algebraic U a) (hb : Branch P U a f) :
    Converse.Def Boxes.Leaves (Cycles.mapGraph (Locus.domain U) (Grid.split ∘ f)) :=
  Locus.graph (D.frames h) ((D.algebraic_iff U a).mp ha) ((D.branch_iff U a f).mp hb)

theorem mixed (h : D.Graded) (hr : RegularSingular D.F) (hu : Locus.Semialgebraic U)
    (s : Fin v → Γ(D.M,⊤)) (hb : Branch P U (D.sections s) f) :
    Converse.Def Boxes.Leaves (Cycles.mapGraph (Locus.domain U) (Grid.split ∘ f)) :=
  D.graph (D.graded hr h) (D.global hu s) hb

end Image

end SharpPeriods.GeometricPeriods
