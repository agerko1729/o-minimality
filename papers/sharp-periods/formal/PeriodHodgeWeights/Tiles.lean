module

public import PeriodHodgeWeights.Vectors
public import PeriodMixedStalks.Points

@[expose] public section

/-!
# Zariski local split presentations at every scheme point
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open AlgebraicBundle GeometricPeriods MixedComparison Hodge
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S}
  (D : Image P) {x y : Schemes.Point S} {r : ℕ}
open HodgeComparison HodgeBundles
variable (W : Flag P) (C : Chart D.M) (f : Fin r → Fin C.r)
variable (hw : RationalFlat W) (hf : DefinableFrames D.F)

theorem span (hx : x ∈ Op.locus (patch D W C f hw hf)) :
    fibers D W x = Submodule.span ℂ
      (range fun i => sectionValue (vector D W C f hw hf (index f i)) x) := by
  have hn := (patch_iff D W C f hw hf (inside D W C f hw hf hx)).mp hx
  obtain ⟨b,hb,he⟩ := available D W C f hn
  let B := basis D W C f hw hf hx
  have hp : (matrix (rows D b) B f).det ≠ 0 := by rwa [show B = _ from rfl,matrix_eq]
  rw [← rows_ker D W hb,kernel _ _ _ hp]
  congr 1
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,rfl⟩ := (index f).surjective i
    exact ⟨j,vector_eq D W C f hw hf hx hb _⟩
  rintro ⟨j,rfl⟩
  exact ⟨index f j,(vector_eq D W C f hw hf hx hb _).symm⟩

def tile : MixedInverseImage.Tile (fibers D W) where
  open_ := (patch D W C f hw hf).val
  ambient := C.basis.restrict (below D W C f hw hf)
  n := width f
  vector i := vector D W C f hw hf (index f i)
  retract := back (frame D W C f hw hf) f
  recover := retract _ _ _
  span _ hx := span D W C f hw hf hx

include hw hf in
theorem covered : (fibers D W).Covered := by
  intro z
  obtain ⟨x,_,hx⟩ := MixedStalks.specializes z (show z ∈ ⊤ from trivial)
  obtain ⟨C,hc⟩ := neighborhood D.M x
  obtain ⟨r,f,he⟩ := nonzero D W C hw hc
  let T := tile D W C f hw hf
  have h : Schemes.origin x ∈ T.open_ := (patch_iff D W C f hw hf hc).mpr he
  exact ⟨T,hx.mem_open T.open_.isOpen h⟩

def part : Part D.M := (fibers D W).part (covered D W hw hf)

end SharpPeriods.HodgeWeights
