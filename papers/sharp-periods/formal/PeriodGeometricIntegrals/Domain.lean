module

public import PeriodGeometricIntegrals.Incidence

@[expose] public section

/-!
# Projecting the incidence recovers exactly the part above the stratum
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

def part {X : Schemes.Space} (l : X ⟶ Y) : Set (RealSpace (j+j)) :=
  {x | ∃ h : x ∈ W.Y, W.point ⟨x,h⟩ ∈ range (Schemes.along l)}

theorem on_stratum : initial '' Z W A g = part W (via W g) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨h,he⟩ := (W.allowed ..).mp (meets W A g ⟨z,hz⟩)
    exact ⟨h,_,he.symm⟩
  · rintro ⟨h,y,hy⟩
    obtain ⟨v,rfl⟩ := (Schemes.affineHomeo K).surjective y
    refine ⟨Fin.append x (A.store v),?_,initial_append ..⟩
    simp only [Z,incidence,mem_ofPred_eq,initial_append,suffix_append]
    refine ⟨h,A.store_mem bot_le,?_⟩
    rw [projection_at,show point W g v = W.point ⟨x,h⟩ from hy]
    exact (W.atPoint ⟨x,h⟩ _ (W.mem _)).mpr rfl

variable [Smooth Y.hom] (M : Partition (Schemes.affine (Op.ring W.U)) univ)

theorem covers : W.Y = ⋃ C ∈ M.pieces, part W (C.enter ≫ enter W) := by
  have : Smooth (Schemes.affine (Op.ring W.U)).hom := GeometricDirect.affine_smooth
  ext x
  simp only [mem_iUnion]
  constructor
  · intro hx
    let s := W.point ⟨x,hx⟩
    let y := Schemes.specMap (Op.char W.U (W.mem ⟨x,hx⟩))
    have he : Schemes.along (enter W) y = s := Op.point_char ..
    obtain ⟨C,hC,h⟩ := M.covers (Schemes.origin y) (mem_univ _)
    obtain ⟨t,ht⟩ := (GeometricStrata.lifts C.enter y).mpr h
    refine ⟨C,hC,hx,t,?_⟩
    rw [Schemes.along_comp,comp_apply,ht,he]
  · rintro ⟨C,_,hx,_⟩
    exact hx

end SharpPeriods.GeometricIntegrals
