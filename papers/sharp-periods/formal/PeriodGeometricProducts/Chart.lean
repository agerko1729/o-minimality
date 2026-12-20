module

public import PeriodGeometricProducts.Restriction

@[expose] public section

/-!
# One chart covering the inverse image under an affine morphism
-/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.GeometricProducts

open Schemes (Chart along)
open scoped AffineRings
variable {S X : Schemes.Space} (p : X ⟶ S) [IsAffineHom p.left] (D : Chart S)

theorem chart : ∃ (C : Chart X) (f : D.ring →ₐ[ℂ] C.ring),
    along p ⁻¹' range D.map = range C.map ∧ ∀ x, along p (C.map x) = D.map (x.comp f) := by
  let U := D.enter.left.opensRange
  have ha : IsAffineOpen U := isAffineOpen_opensRange D.enter.left
  let C := Chart.fromOpen (p.left ⁻¹ᵁ U) (ha.preimage p.left)
  have hs : C.support = p.left ⁻¹' D.support := Chart.support_open_eq _ _
  have hl : range (C.enter ≫ p).left ⊆ range D.enter.left := by
    rintro _ ⟨v,rfl⟩
    exact hs.subset ⟨v,rfl⟩
  let g := Schemes.lift D.enter (C.enter ≫ p) hl
  refine ⟨C,Schemes.algebraMapOf g,?_,?_⟩
  · rw [C.image,D.image,hs]
    ext x
    exact Iff.rfl
  intro x
  change (Schemes.specMap x ≫ C.enter) ≫ p = Schemes.specMap (x.comp _) ≫ D.enter
  rw [Schemes.spec_comp,Schemes.spec_recover,Category.assoc,Category.assoc,Schemes.lift_fac]

end SharpPeriods.GeometricProducts
