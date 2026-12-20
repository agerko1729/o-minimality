module

public import PeriodGeometricIntegrals.Domain
public import PeriodGeometricIntegrals.Continuation
public import PeriodGeometricIntegrals.Graph

@[expose] public section

/-!
# Quantified presentation of each scalar graph on an algebraic stratum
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
variable [Smooth Y.hom] {P : Pair Y} (D : Image P) (a : Op.sections W.U D.M)
  (f : RealSpace (j+j) → ℂ) (hf : Single D W a f) (hD : GeometricComparison.regular D)

def Supplied {b : ℕ} (S : Set (RealSpace b)) (v : RealSpace b → ℂ) : Prop :=
  ∃ (q N : ℕ) (T : Diagram.Branch b q 2 N 0), Hartshorne.Given T ∧ T.graph = Cycles.mapGraph S (scalar ∘ v)

include hf hD in
theorem supplied (C : Piece (Schemes.affine (Op.ring W.U))) (hC : Modeled P (enter W) C) :
    Supplied (part W (C.enter ≫ enter W)) f := by
  obtain ⟨V,hs,ht,rfl,h,⟨B⟩⟩ := hC
  have : Smooth (Schemes.affine V.R).hom := hs
  have := ht
  let A := AffineRings.affine V.R
  let g := V.enter
  obtain ⟨Q,d,hd,hp⟩ := compare D (via W g) h B a A hD (through W g)
  obtain ⟨N,T,hT,e⟩ := diagram_graph Q (described W A g) (continued W A g D a f hf Q hp)
    (fun z hz => used W A g D a Q hp ⟨z,hz⟩) hd
  rw [on_stratum] at e
  exact ⟨_,N,T,hT,e⟩

include hf hD in
theorem decompose :
    ∃ M : Partition (Schemes.affine (Op.ring W.U)) univ,
      (W.Y = ⋃ C ∈ M.pieces, part W (C.enter ≫ enter W)) ∧
      ∀ C ∈ M.pieces, Supplied (part W (C.enter ≫ enter W)) f := by
  have : Smooth (Schemes.affine (Op.ring W.U)).hom := GeometricDirect.affine_smooth
  obtain ⟨M,hM⟩ := partition P (enter W)
  exact ⟨M,covers W M,fun C h => supplied W D a f hf hD C (hM C h)⟩

end SharpPeriods.GeometricIntegrals
