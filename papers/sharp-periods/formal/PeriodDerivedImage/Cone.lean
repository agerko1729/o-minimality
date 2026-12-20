module

public import PeriodDerivedImage.Map
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

@[expose] public section

/-!
# Acyclicity of a mapping cone detects quasi-isomorphisms
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.DerivedImage

open HomologicalComplex
variable {C : Type*} [Category* C] [Abelian C]
variable (K : CochainComplex C ℤ)

open DerivedCategory CochainComplex
open scoped ZeroObject
attribute [local instance] HasDerivedCategory.standard

theorem q_zero : IsZero (Q.obj K) ↔ K.Acyclic := by
  constructor
  · intro h i
    apply (K.exactAt_iff_isZero_homology i).mpr
    exact ((DerivedCategory.homologyFunctor _ i).map_isZero h).of_iso
      ((homologyFunctorFactors _ i).app K).symm
  · intro h
    let Z : CochainComplex C ℤ := 0
    let φ : K ⟶ Z := 0
    have hz : IsZero Z := isZero_zero _
    have : QuasiIso φ := ⟨fun i => (quasiIsoAt_iff_exactAt φ i (h i)).mpr (Z.acyclic_of_isZero hz i)⟩
    exact (Q.map_isZero hz).of_iso (asIso (Q.map φ))

variable {K} {L : CochainComplex C ℤ}

theorem cone_iff (φ : K ⟶ L) : (mappingCone φ).Acyclic ↔ QuasiIso φ := by
  rw [← q_zero, ← isIso_Q_map_iff_quasiIso]
  exact Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ (mappingCone_triangle_distinguished φ)

end SharpPeriods.DerivedImage
