module

public import PeriodGeometricIntegrals.Language

@[expose] public section

/-!
# Equivalence and finite diagram presentations for geometric periods
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open CategoryTheory AlgebraicGeometry GeometricPeriods GeometricStrata AlgebraicBundle
open AlgebraicBundleSheet RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry AffineRings
open SharpLN.LN SharpLN.Filtration GeometricScalar Stokes.Description Volumes Boxes

open Converse
structure Claims : Prop where
  diagrams : ∀ {Y : Schemes.Space} {j : ℕ} (W : Window Y j)
    [Smooth Y.hom] {P : Pair Y} (D : Image P) (a : Op.sections W.U D.M)
    (f : RealSpace (j+j) → ℂ), Single D W a f → GeometricComparison.regular D →
    ∃ M : Partition (Schemes.affine (Op.ring W.U)) univ,
      (W.Y = ⋃ C ∈ M.pieces, part W (C.enter ≫ enter W)) ∧
      ∀ C ∈ M.pieces, Supplied (part W (C.enter ≫ enter W)) f
  least : ∀ d L, Included (GeometricGlobal.language d) L ↔ Integrals L
  scheme : ∀ d J n (X : Set (RealSpace n)),
    Def (GeometricGlobal.language d) X ↔ Def (LocalPeriods.LocalClass.Generated J) X
  projective : ∀ d J n (X : Set (RealSpace n)),
    Def (GeometricGlobal.language d) X ↔ Def (Realized.Projective J) X

theorem verified : Claims := ⟨@decompose,minimal,intrinsic,projective⟩

end SharpPeriods.GeometricIntegrals
