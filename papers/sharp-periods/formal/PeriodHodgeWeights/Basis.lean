module

public import PeriodHodgeWeights.Regular
public import PeriodHodgeWeights.Kernel
public import PeriodMixedInverseImage.Betti

@[expose] public section

/-!
# The annihilator of the weight subspace in algebraic frame coordinates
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

def fibers : MixedInverseImage.Fibers D.M :=
  fun x => (W x).comap (D.identify.toDR x).symm.toLinearMap

def rows (b : Fin r → Dual D.M x) : Fibre D.M x →ₗ[ℂ] Vec r :=
  (read D b).comp (D.identify.toDR x).symm.toLinearMap

theorem rows_ker {b : Fin r → Dual D.M x} (h : Fits D W b) :
    (rows D b).ker = fibers D W x := by
  rw [rows,LinearMap.ker_comp,h.kernel]
  rfl

theorem matrix_eq (hx : x ∈ Op.locus C.U) (b : Fin r → Dual D.M x) :
    matrix (rows D b) (Map.Frame.basis x C.basis hx) f = minor D C f b := by
  ext i j
  rw [matrix,Map.Frame.basis_eq]
  exact section_eq D b _ i

theorem nonzero (hw : RationalFlat W) (hx : x ∈ Op.locus C.U) :
    ∃ (r : ℕ) (f : Fin r → Fin C.r),product D W C f f x ≠ 0 := by
  obtain ⟨r,b,hb⟩ := exists_frame D W hw x
  have h : Surjective (rows D b) := hb.onto.comp (D.identify.toDR x).symm.surjective
  obtain ⟨f,hf⟩ := pivot (rows D b) (Map.Frame.basis x C.basis hx) h
  rw [matrix_eq] at hf
  refine ⟨r,f,?_⟩
  rw [product_eq D W C f f hb]
  exact mul_ne_zero hf hf

theorem available (hx : product D W C f f x ≠ 0) :
    ∃ b : Fin r → Dual D.M x,Fits D W b ∧ (minor D C f b).det ≠ 0 := by
  have he : Available D W r x := by_contra fun h => hx (product_zero D W C f f h)
  obtain ⟨b,hb⟩ := he
  rw [product_eq D W C f f hb] at hx
  exact ⟨b,hb,left_ne_zero_of_mul hx⟩

end SharpPeriods.HodgeWeights
