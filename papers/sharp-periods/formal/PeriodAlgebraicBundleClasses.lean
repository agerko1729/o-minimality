module

public import PeriodAlgebraicBundleClasses.Natural
public import PeriodGeometricGlobal
public import PeriodDiagramStack

@[expose] public section

/-! # Comparison of intrinsic sections on a whole smooth stratum -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleClasses
open CategoryTheory AlgebraicGeometry Filter
open AlgebraicBundle AlgebraicBundleOrigin AlgebraicBundleSheet AlgebraicBundleDiagram
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
    (D : GeometricPeriods.Image P) (C : Chart D.M)

theorem shapes (G : Diagram.Shape) : Resolved G :=
  fun _ _ _ _ _ T _ E _ w => DiagramStack.origin T E w
theorem eligible {G : Diagram.Shape} {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K]
    (T : Rings K G) {k} (w : T.H k) : Eligible T w := resolved T w (shapes G)
theorem entire {G : Diagram.Shape} (T : Rings C.ring G) (E : T.Presentation)
    (L : GeometricDiagram.Link T P.degree P.p P.i (base D C) univ)
    (hD : RegularSingular D.F) (hs : AlgebraicBundleApproach.Surjects T) (w : T.H P.degree) :
    ∃! s,Agrees D C T E L w s := by
  obtain ⟨v,hv⟩ := chart D C T E L hD hs w (eligible T w)
  refine ⟨v,hv,fun u hu => ?_⟩
  apply RationalMorphism.separates
  intro x hx a
  obtain ⟨t,rfl⟩ := onto D C hx
  obtain ⟨b,rfl⟩ := (D.dual _).surjective a
  obtain ⟨c,rfl⟩ := (L.homology _).surjective b
  exact (D.eval _ _ _).trans ((hu _ c).trans ((hv _ c).symm.trans (D.eval _ _ _).symm))

variable [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
theorem realizes (hD : RegularSingular D.F) : Realizes D :=
  fun _ z => global D z hD (fun m => shapes (Cech.shape m))

theorem canonical (d : ℤ) : Realizes (GeometricGlobal.image P d) :=
  realizes _ (GeometricGlobal.regular P d)

theorem comparison (hD : RegularSingular D.F) : ∃! u,Identifies D u :=
  sheaf D (realizes D hD)

structure Claims : Prop where
  diagram : ∀ {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S} (D : GeometricPeriods.Image P)
    (C : Chart D.M) {G : Diagram.Shape} (T : Rings C.ring G) (E : T.Presentation)
    (L : GeometricDiagram.Link T P.degree P.p P.i (base D C) univ),
    RegularSingular D.F → AlgebraicBundleApproach.Surjects T → ∀w : T.H P.degree,∃! s,Agrees D C T E L w s
  canonical : ∀ {S : Schemes.Space} [Smooth S.hom] (P : GeometricPeriods.Pair S)
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] (d : ℤ),Realizes (GeometricGlobal.image P d)
  regular : ∀ {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] (D : GeometricPeriods.Image P),
    RegularSingular D.F → Realizes D ∧ ∃! u,Identifies D u
theorem verified : Claims :=
  ⟨fun D C _ T E L hr hs w => entire D C T E L hr hs w,
    fun _ _ _ d => canonical d,fun D h => ⟨realizes D h,comparison D h⟩⟩
end SharpPeriods.AlgebraicBundleClasses
