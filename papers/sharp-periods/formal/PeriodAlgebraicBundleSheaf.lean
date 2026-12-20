module

public import PeriodAlgebraicBundleSheaf.Comparison

@[expose] public section

/-! # Characterization of the intrinsic connection by its Čech operator -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheaf
open CategoryTheory AlgebraicGeometry LocalPeriods LocalPeriods.LocalClass
open scoped Topology Schemes AlgebraicGeometry
variable {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X)
  [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  (k : ℕ)
open AlgebraicBundle
attribute [local irreducible] Schemes.Regions.covering Embeddings.generators FormalConnection.scheme
def Intrinsic (F : Connection (source p f k)) :=
  ∀ (U : Op S) (d : Site.Derv U) (w : Op.sections U (source p f k))
    (T : LocalClass.Site p f) (z : T.Classes k) (i : T.openSet≤U.val),
    Presents (read p f k U.val w) (T.rep z) →
      Presents (read p f k U.val ((F.affine U).apply d w)) (T.rep (Site.deriv i d z))
theorem actual : Intrinsic p f k (connection p f k) := by
  intro U d w T z i h
  change Presents (read p f k U.val (delta p f k d w)) _
  rw [evaluates]
  exact represents d _ z i h
theorem exists_unique : ∃!F,Intrinsic p f k F := by
  let G := connection p f k
  refine ⟨G,actual p f k,fun F h => AlgebraicBundleAction.connection_ext fun U => ?_⟩
  refine AlgebraicBundleAction.Affine.flat_ext fun d x => ?_
  apply (read p f k U.val).injective
  apply Subtype.ext
  funext y
  let t := read p f k U.val x
  obtain ⟨T,hT,z,_,hz,_⟩ := LocalClass.nearby t t y
  have i : T.openSet≤U.val := hz.choose
  exact ((h U d x T z i hz).choose_spec _ hT).trans ((actual p f k U d x T z i hz).choose_spec _ hT).symm

end SharpPeriods.AlgebraicBundleSheaf


end

/-! ## The D-module comparison on arbitrary smooth strata -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheaf
open CategoryTheory AlgebraicGeometry LocalPeriods LocalPeriods.LocalClass AlgebraicBundle
open scoped Topology Schemes AlgebraicGeometry AffineArithmetic
variable {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
  (D : GeometricPeriods.Image P) (hr : RegularSingular D.F) {V W : S.left.Opens}
open AlgebraicBundleClasses (realizes)
variable [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
attribute [local instance] AlgebraicBundleIntrinsic.compact

theorem commutes (E : GeometricPeriods.Image P) (he : RegularSingular E.F) (v : E.M ⟶ D.M)
    (hv : GeometricComparison.Matches D E v) :
    morphism E he ≫ v = morphism D hr := by
  ext U t
  exact (realizes D hr).transfer (realizes E he) hv (read P.p P.i P.degree U t)

def IsoClaim :=
  ∃!e : intrinsic P ≅ D.M,Matches D e.hom ∧
    AlgebraicBundleAction.Isomorphism (AlgebraicBundleAction.lift D.F) (dModule (P:=P)) e

structure Claims : Prop where
  canonical : ∀ {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X)
    [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
    (k : ℕ),∃!F,Intrinsic p f k F
  singular : ∀ {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] (D : GeometricPeriods.Image P),
    RegularSingular D.F → ∃!m,Identifies D m
  smooth : ∀ {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] [Smooth P.p.left] [Smooth (P.i ≫ P.p).left],
    (∀ d : ℤ,IsoClaim (GeometricGlobal.image P d)) ∧
    ∀D : GeometricPeriods.Image P, RegularSingular D.F → IsoClaim D

theorem verified : Claims where
  canonical := @exists_unique
  singular D h := comparison D h
  smooth := by
    intro S _ P _ _ _ _
    exact ⟨fun d => isomorphism _ (GeometricGlobal.regular _ d),fun D h => isomorphism D h⟩
end SharpPeriods.AlgebraicBundleSheaf
