module

public import PeriodRelativeBettiPerverse.Shift
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

@[expose] public section

/-!
# The action of truncation triangles on ordinary cohomology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Perverse

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated CategoryTheory.Pretriangulated
open DerivedCategory.HomologySequence

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang _) (n : ℤ)

include hT in
theorem first (h : ∀ i ≤ n, IsZero ((H A i).obj T.obj₃)) : IsIso ((H A n).map T.mor₁) := by
  have : Epi ((H A n).map T.mor₁) :=
    (epi_homologyMap_mor₁_iff T hT n).mpr ((h n le_rfl).eq_of_tgt _ _)
  have : Mono ((H A n).map T.mor₁) :=
    (mono_homologyMap_mor₁_iff T hT (n-1) n (by omega)).mpr ((h (n-1) (by omega)).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

include hT in
theorem second (h : ∀ i ≥ n, IsZero ((H A i).obj T.obj₁)) : IsIso ((H A n).map T.mor₂) := by
  have : Mono ((H A n).map T.mor₂) :=
    (mono_homologyMap_mor₂_iff T hT n).mpr ((h n le_rfl).eq_of_src _ _)
  have : Epi ((H A n).map T.mor₂) :=
    (epi_homologyMap_mor₂_iff T hT n (n+1) rfl).mpr ((h (n+1) (by omega)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

variable {B : Type*} [Category* B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ (n : ℤ), (shiftFunctor B n).Additive] [Pretriangulated B]
  (d : ℤ) (s : TStructure B) (j : B ⥤ DerivedCategory A) [j.CommShift ℤ] [j.IsTriangulated]

structure Bounds : Prop where
  le : ∀ (X : B) n, s.IsLE X n → (uniform d A).IsLE (j.obj X) n
  ge : ∀ (X : B) n, s.IsGE X n → (uniform d A).IsGE (j.obj X) n

variable {d s j} (b : Bounds d s j) (X : B) (k : ℤ)

include b in
theorem Bounds.below (h : k ≤ n-d) : IsIso ((H A k).map (j.map ((s.truncLEι n).app X))) := by
  let t := (s.triangleLEGT n).obj X
  let hT := j.map_distinguished _ (s.triangleLEGT_distinguished n X)
  apply first (j.mapTriangle.obj t) hT k
  intro i hi
  exact (cosupport d A (j.obj ((s.truncGT n).obj X)) (n+1)).mp
    (b.ge _ _ (s.isGE_truncGT_obj X n (n+1))) i (by omega)

include b in
theorem Bounds.above (h : n-d ≤ k) : IsIso ((H A k).map (j.map ((s.truncGEπ n).app X))) := by
  let t := (s.triangleLTGE n).obj X
  let hT := j.map_distinguished _ (s.triangleLTGE_distinguished n X)
  apply second (j.mapTriangle.obj t) hT k
  intro i hi
  exact (support d A (j.obj ((s.truncLT n).obj X)) (n-1)).mp
    (b.le _ _ (s.isLE_truncLT_obj X n (n-1))) i (by omega)

end SharpPeriods.RelativeBetti.Perverse
