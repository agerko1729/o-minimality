module

public import PeriodSmoothProjective.Geometry

@[expose] public section

/-!
# Refinement of the original degree-one affine charts as maps of schemes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj.Closed

open scoped BigOperators

open MvPolynomial Koszul AlgebraicGeometry CategoryTheory

variable {ι K R : Type} [Field K] [LinearOrder ι] [Fintype ι] [CommRing R] [Algebra K R]
  {𝒜 : ℕ → Submodule K R} [GradedRing 𝒜] {p : ι → R} (h : Proj.Standard K p 𝒜)
  (C : Cover K p) (a : C.Index) (i : ι)

include h in
omit [GradedRing 𝒜] [Fintype ι] in
theorem coeff_degree : C.coeff a ∈ 𝒜 C.d := by
  rw [← h]
  exact ⟨C.form a,C.homogeneous a,rfl⟩

theorem prod_cell : prodAt C.new (C.cell a i).val = prodAt p (basic i).val * C.coeff a := by
  rw [Cover.cell,prod_basic,prod_basic,C.new_idx,mul_comm]

def refineMap : Proj.Homogeneous K p 𝒜 (basic i) →+* Proj.Homogeneous K C.new 𝒜 (C.cell a i) :=
  HomogeneousLocalization.awayMap 𝒜 (coeff_degree h C a) (prod_cell C a i)

theorem refine_fraction (x : Proj.Homogeneous K p 𝒜 (basic i)) :
    C.equiv 𝒜 h (C.cell a i) (refineMap h C a i x) = C.pull a i (Proj.equivalence K p 𝒜 h (basic i) x) := by
  apply Subtype.ext
  change (refineMap h C a i x).val = C.toAmbient a i x.val
  rw [refineMap,HomogeneousLocalization.val_awayMap]
  rfl

theorem refinement :
    Spec.map (CommRingCat.ofHom (C.pull a i).toRingHom) ≫ toAffine 𝒜 p h i = C.spec 𝒜 h (C.cell a i) := by
  have hh : CommRingCat.ofHom (Proj.equivalence K p 𝒜 h (basic i)).toRingHom ≫
      CommRingCat.ofHom (C.pull a i).toRingHom = CommRingCat.ofHom (refineMap h C a i) ≫
      CommRingCat.ofHom (C.equiv 𝒜 h (C.cell a i)).toRingHom := by
    apply CommRingCat.hom_ext
    ext x : 1
    exact (refine_fraction h C a i x).symm
  rw [toAffine,Cover.spec,← Category.assoc,← Spec.map_comp,hh,Spec.map_comp,Category.assoc,refineMap,
    AlgebraicGeometry.Proj.SpecMap_awayMap_awayι]
  rfl

end SharpPeriods.SmoothProj.Closed
