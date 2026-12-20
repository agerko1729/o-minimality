module

public import PeriodHodgeWeights.Retract
public import PeriodHodgeWeights.Ratio

@[expose] public section

/-!
# The algebraic local generators specialize to a basis of the kernel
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

abbrev below : patch D W C f hw hf ≤ C.U := Op.basic_le ..
abbrev frame := C.basis.frame (below D W C f hw hf)
abbrev coeff (j : Fin C.r) (i : Fin r) := ratio D W C f hw hf (Function.update f i j)

def vector (j : Fin C.r) := eliminate (frame D W C f hw hf) f (coeff D W C f hw hf) j

variable (hx : x ∈ Op.locus (patch D W C f hw hf))
abbrev inside : x ∈ Op.locus C.U := below D W C f hw hf hx
abbrev basis := Map.Frame.basis x C.basis (inside D W C f hw hf hx)

theorem frame_eq (j : Fin C.r) : sectionValue (frame D W C f hw hf j) x = basis D W C f hw hf hx j := by
  rw [basis,Map.Frame.basis_eq]
  exact (congrArg (fun v => sectionValue v x) (C.basis.res le_rfl (below D W C f hw hf) j)).symm.trans
    (MixedStalks.restrict_value x (below D W C f hw hf) hx _)

theorem vector_eq {b : Fin r → Dual D.M x} (h : Fits D W b) (j : Fin C.r) :
    sectionValue (vector D W C f hw hf j) x =
      project (rows D b) (basis D W C f hw hf hx) f (basis D W C f hw hf hx j) := by
  have hm : Schemes.origin x ∈ (patch D W C f hw hf).val := hx
  rw [project_eq,vector,eliminate,← MixedStalks.germ D.M x hm]
  simp only [map_sub,map_sum,MixedStalks.germ D.M x hm,MixedStalks.multiple (M := D.M) x hm,
    frame_eq D W C f hw hf hx,coeff,at_ratio D W C f hw hf hx h,basis,matrix_eq]

end SharpPeriods.HodgeWeights
