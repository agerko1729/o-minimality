module

public import PeriodGeometricDirect.Basis

@[expose] public section

/-!
# Rebasing a smooth diagram on integral subvarieties of the parameter space
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricDirect

open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleRealization GeometricStrata
open scoped Schemes
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
  (B : Rings K G) [∀ i,Algebra.Smooth K (B.R i)] (k : ℕ)

theorem extend_chart {L : Type} [CommRing L] [Algebra ℂ L] [IsDomain L] [Algebra.Smooth ℂ L]
    (f : K →ₐ[ℂ] L) :
    ∃ a : L, a ≠ 0 ∧ ∀ b,a ∣ b → Algebra.IsStandardSmooth ℂ (Schemes.Away b) ∧
      Model B ((Schemes.localize b).comp f) k := by
  let _ := Localization.action f
  have := Localization.tower f
  let T := tensor L B
  have : ∀ j, Algebra.Smooth L (T.R j) := smooth L B
  have : ∀ j, Algebra.Smooth ℂ (T.R j) := fun j => Algebra.Smooth.comp ℂ L (T.R j)
  obtain ⟨a,ha,h⟩ := dense T k
  refine ⟨a,ha,fun b hb => ?_⟩
  obtain ⟨hs,D,v,hd,hv,hw⟩ := h b hb
  exact ⟨hs,D,(incl L B).comp v,hd,(cartesian L B).comp hv,hw⟩

theorem diagram (A : Site (Schemes.affine K)) :
    ∃ (D : Site (Schemes.affine K)) (W : Set (Schemes.affine K).left),
      IsOpen W ∧ D.support = W ∩ A.support ∧ Algebra.IsStandardSmooth ℂ D.R ∧
        Model B (Schemes.algebraMapOf D.enter) k := by
  obtain ⟨a,ha,hs⟩ := SpecializationStrata.generic_smooth A.R
  let C := A.shrink a ha
  have : Algebra.IsStandardSmooth ℂ C.R := hs
  obtain ⟨b,hb,h⟩ := extend_chart B k (Schemes.algebraMapOf C.enter)
  obtain ⟨ht,hD⟩ := h b dvd_rfl
  let D := C.shrink b hb
  obtain ⟨U,hU,he⟩ := A.shrink_open a ha
  obtain ⟨V,hV,he'⟩ := C.shrink_open b hb
  refine ⟨D,V ∩ U,hV.inter hU,he'.trans ((congrArg (V ∩ ·) he).trans (inter_assoc ..).symm),ht,?_⟩
  have eq : Schemes.algebraMapOf (Schemes.principal b ≫ C.enter) =
      (Schemes.localize b).comp (Schemes.algebraMapOf C.enter) := by
    apply Schemes.spec_inj
    rw [Schemes.spec_comp,Schemes.spec_recover,Schemes.spec_recover]
    rfl
  rw [← eq] at hD
  exact hD

end SharpPeriods.GeometricDirect
