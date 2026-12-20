module

public import PeriodAlgebraicBundleCovariant.Image

@[expose] public section

/-! # Intrinsic completed classes and regular algebraic realizations on a smooth stratum -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCovariant
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech AlgebraicBundleBase
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundle GeometricDiagram AlgebraicBundleClasses
open AlgebraicBundleSmooth (data coordinates computes)
variable {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    (D : GeometricPeriods.Image P) (C : Chart D.M) [Nontrivial C.ring]
    (A : LocalPeriods.Atlas P.p P.i (AlgebraicBundleClasses.test D C)) (hD : RegularSingular D.F)
attribute [local instance] AlgebraicBundleSmooth.modules

def Identifies (e : A.Classes P.degree →ₗ[C.ring] C.sections) : Prop :=
  (∀ w, Computes D C A w (e w)) ∧
  (∀ d w,(D.F.affine C.U).apply d (e w)=e ((gauss D C A).apply d w)) ∧ Linear D C A e ∧ Stable.Split e

include hD in
theorem comparison : ∃!e,Identifies D C A e :=
  ⟨sections D C A hD,⟨period D C A hD,covariant D C A hD,differential D C A hD,split D C A hD⟩,
    fun _ h => LinearMap.ext fun w => AlgebraicBundleSmooth.separates D C A w (h.1 w) (period D C A hD w)⟩
theorem smooth_comparison [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] :
    Identifies D C A (AlgebraicBundleSmooth.sections D C A hD).toLinearMap := by
  rw [← smooth]
  exact ⟨period D C A hD,covariant D C A hD,differential D C A hD,split D C A hD⟩

attribute [local instance] finite
structure Claims : Prop where
  singular : ∀ {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    (D : GeometricPeriods.Image P) (C : Chart D.M) [Nontrivial C.ring]
    (A : LocalPeriods.Atlas P.p P.i (AlgebraicBundleClasses.test D C)),
    RegularSingular D.F → ∃!e,Identifies D C A e
  smooth : ∀ {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    (D : GeometricPeriods.Image P) (C : Chart D.M) [Nontrivial C.ring]
    (A : LocalPeriods.Atlas P.p P.i (AlgebraicBundleClasses.test D C)) (hD : RegularSingular D.F)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left],
      Identifies D C A (AlgebraicBundleSmooth.sections D C A hD).toLinearMap
  kernel : ∀ {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    (D : GeometricPeriods.Image P) (C : Chart D.M) [IsDomain C.ring]
    (A : LocalPeriods.Atlas P.p P.i (AlgebraicBundleClasses.test D C)) (hD : RegularSingular D.F)
    {N : ℕ} (M : DiagramCover.Resolution (terms A) N) (B : DiagramStack.Layout (terms A) M) (hk : P.degree+2 ≤ N),
    ∃Z : AlgebraicBundleHorizontal.Patch B P.degree,
      (∀w,w ∈ (sections D C A hD).ker ↔ Z.lift (reduction D C A w) = 0) ∧
      (∀u,u ∈ (sections D C A hD).range ↔ ∃w,Z.lift (reduction D C A w) = request D C A hD M B hk Z u)
theorem verified : Claims where
  singular := @comparison
  smooth := @smooth_comparison
  kernel D C _ A hD _ M B hk := by
    obtain ⟨Z⟩ := AlgebraicBundleHorizontal.exists_patch B _
    exact ⟨Z,kernel D C A hD M B hk Z,obstruction D C A hD M B hk Z⟩
end SharpPeriods.AlgebraicBundleCovariant
