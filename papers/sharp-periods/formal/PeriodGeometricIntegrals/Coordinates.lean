module

public import PeriodGeometricIntegrals.Comparison

@[expose] public section

/-!
# Algebraic coordinates of scalar periods after a change of affine base
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open CategoryTheory AlgebraicGeometry GeometricPeriods GeometricStrata AlgebraicBundle
open AlgebraicBundleSheet RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry AffineRings
open SharpLN.LN SharpLN.Filtration GeometricScalar Stokes.Description Volumes Boxes
variable {Y : Schemes.Space} {j : ℕ} (W : Window Y j)
  {K : Type} [CommRing K] [Algebra ℂ K] (A : Emb K)
  (g : Schemes.affine K ⟶ Schemes.affine (Op.ring W.U))

abbrev enter : Schemes.affine (Op.ring W.U) ⟶ Y := (Op.chart W.U).enter
abbrev via := g ≫ enter W
abbrev point := GeometricDiagram.points (via W g)

theorem through : ⊤ ≤ (via W g).left ⁻¹ᵁ W.U.val := by
  intro x _
  have h : (via W g).left x ∈ (Op.chart W.U).support := ⟨g.left x,rfl⟩
  have e : (Op.chart W.U).support = W.U.val := Schemes.Chart.support_open_eq ..
  exact e.subset h

theorem point_eq (x : Pt K) : point W g x = Op.point W.U (x.comp (Schemes.algebraMapOf g)) := by
  change Schemes.along (via W g) (Schemes.specMap x) = _
  rw [via,Schemes.along_comp]
  exact congrArg (Schemes.along (Op.chart W.U).enter) (Schemes.affine_apply g x)

def projection (x : RealSpace A.dim) := Grid.split (fun i => A.value (Schemes.algebraMapOf g (W.coord i)) x)

theorem polynomial : Tuple (projection W A g) := by
  intro i
  cases i using Fin.addCases with
  | left i => simp only [projection, Grid.split, Fin.append_left]; exact (A.polynomial _).real
  | right i => simp only [projection, Grid.split, Fin.append_right]; exact (A.polynomial _).imag

theorem projection_at (x : Pt K) :
    projection W A g (A.store x) = Grid.split (fun i => Op.value W.U (W.coord i) (point W g x)) := by
  rw [point_eq,projection]
  apply congrArg Grid.split
  funext i
  rw [A.value_store,Op.value_eq _ _ (Op.mem ..),Op.char_point]
  rfl

end SharpPeriods.GeometricIntegrals
