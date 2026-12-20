module

public import PeriodDerivedImage.Sheaves
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

@[expose] public section

/-!
# The shifted relative cone in a short exact sequence
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.DerivedImage

open Pretriangulated

variable {C : Type*} [Category* C]

section Triangles

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- Compatible comparison maps on the absolute objects induce
a comparison on the relative objects. -/
theorem fiber_iso (S T : Triangle C) (hs : S ∈ distTriang C) (ht : T ∈ distTriang C)
    (b : S.obj₂ ≅ T.obj₂) (c : S.obj₃ ≅ T.obj₃) (e : S.mor₂ ≫ c.hom = b.hom ≫ T.mor₂) :
    ∃ a : S.obj₁ ≅ T.obj₁, S.mor₁ ≫ b.hom = a.hom ≫ T.mor₁ ∧
      S.mor₃ ≫ (shiftFunctor C 1).map a.hom = c.hom ≫ T.mor₃ := by
  obtain ⟨a, p, q⟩ := complete_distinguished_triangle_morphism₁ S T hs ht b.hom c.hom e
  let φ : S ⟶ T := ⟨a, b.hom, c.hom, p, e, q⟩
  have : IsIso a := isIso₁_of_isIso₂₃ φ hs ht (inferInstanceAs (IsIso b.hom))
    (inferInstanceAs (IsIso c.hom))
  exact ⟨asIso a, p, q⟩

end Triangles

variable [Abelian C]
attribute [local instance] HasDerivedCategory.standard

abbrev atZero (C : Type*) [Category* C] [Abelian C] :=
  HomologicalComplex.single C (ComplexShape.up ℤ) 0

/-- The cone of the map of sheaves, shifted by minus one. -/
abbrev cone {A B : C} (g : A ⟶ B) := CochainComplex.mappingCocone ((atZero C).map g)

def coneIso {S : ShortComplex C} (h : S.ShortExact) :
    DerivedCategory.Q.obj ((atZero C).obj S.X₁) ≅ DerivedCategory.Q.obj (cone S.g) := by
  let T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCocone.triangle ((atZero C).map S.g))
  let hT := DerivedCategory.mappingCocone_triangle_distinguished ((atZero C).map S.g)
  have k := fiber_iso h.singleTriangle T h.singleTriangle_distinguished hT
    (Iso.refl _) (Iso.refl _) ((Category.comp_id T.mor₂).trans (Category.id_comp T.mor₂).symm)
  exact k.choose

end SharpPeriods.DerivedImage
