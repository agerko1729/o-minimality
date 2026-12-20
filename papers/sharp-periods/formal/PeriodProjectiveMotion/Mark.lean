module

public import PeriodProjectiveMotion.Product

@[expose] public section

/-!
# The closed algebraic union of the graphs of the moving points
-/

noncomputable section

namespace SharpPeriods.ProjectiveMotion

open Set Function Filter CategoryTheory AlgebraicGeometry
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open DeligneTerms (Pure)
open DeligneCech (points)
open PureAtlas (structureMap)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {S X A Z : Space} {n : ℕ}


variable [IsProper X.hom] (b : Fin n → (S ⟶ X))
def closedSet : TopologicalSpace.Closeds (ambient S X).left :=
  ⟨⋃ j,range (graph (b j)).left,isClosed_iUnion_of_finite fun j => (graph (b j)).left.isClosedEmbedding.isClosed_range⟩
abbrev ideal := Scheme.IdealSheafData.vanishingIdeal (closedSet b)
abbrev source := Over.mk ((ideal b).subschemeι ≫ (ambient S X).hom)
def inclusion : source b ⟶ ambient S X := Over.homMk (ideal b).subschemeι rfl
instance closed_mark : IsClosedImmersion (inclusion b).left :=
  inferInstanceAs (IsClosedImmersion (ideal b).subschemeι)

def Union (i : Z ⟶ ambient S X) := range (along i)=⋃ j,range (along (graph (b j)))

theorem union [LocallyOfFiniteType S.hom] : Union b (inclusion b) := by
  have := finite (S:=S) (X:=X)
  have : LocallyOfFiniteType (source b).hom := by rw [←(inclusion b).w];infer_instance
  unfold Union
  rw [Schemes.closed_image (inclusion b)]
  change Schemes.origin ⁻¹' range (ideal b).subschemeι=_
  rw [Scheme.IdealSheafData.range_subschemeι,ideal,Scheme.IdealSheafData.coe_support_vanishingIdeal]
  change Schemes.origin ⁻¹' (⋃ j,range (graph (b j)).left)=_
  rw [preimage_iUnion]
  exact iUnion_congr fun j => (Schemes.closed_image (graph (b j))).symm

abbrev Distinct := ∀ x,Injective (fun j => along (b j) x)
variable (v : Distinct b) (i : Z ⟶ ambient S X) (k : Union b i)
def model : GraphProduct.Product (Y:=Point X) (along (base S X)) (range (along i)) n where
  e := product S X
  first _ := rfl
  m j := ⟨along (b j),Schemes.continuous_along _⟩
  distinct := v
  marked x := by
    rw [k,mem_iUnion]
    constructor
    · rintro ⟨j,y,rfl⟩
      change ∃ j',along (b j') ((product S X (along (graph (b j)) y)).1)=_
      rw [components]
      exact ⟨j,rfl⟩
    rintro ⟨j,g⟩
    refine ⟨j,along (base S X) x,(product S X).injective ?_⟩
    rw [components]
    exact Prod.ext rfl g

end SharpPeriods.ProjectiveMotion
