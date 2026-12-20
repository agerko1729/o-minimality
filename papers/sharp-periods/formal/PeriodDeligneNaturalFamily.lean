module

public import PeriodDeligneUniqueModification
public import PeriodDeligneMarkedAdmissibility

@[expose] public section

/-! # Integrality of every nonempty standard fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNaturalFamily
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap DeligneArrows
open DeligneFamilies (PureAt)
open DeligneExceptional (Model)
open DeligneTerms (Pure)
variable (A B:Family K)


open DeligneFamilyModel (Presentation)
open DeligneMarkedModel (Eligible)
open DeligneProjectiveCurves (ClassicalFibers)
variable {A B} (T:Presentation A B)
attribute [local instance] MvPolynomial.gradedAlgebra
theorem integral {X:Space} (h:DeligneProjectiveCurves.Standard X) (d:Nonempty X.left) :
    AlgebraicGeometry.IsIntegral X.left := by
  cases h with
  | curve _ b _ => exact b
  | @linear n e =>
    have : IsIso e.hom.left := inferInstance
    let U := PureProjective.scheme n
    let p := PureProjective.axes n
    let h := PureProjective.standard n
    let a := PureProjective.homogeneous n
    let b := PureProjective.generate n
    obtain ⟨i,_,_⟩ := (PureEmbedded.opens h a b).exists_eq (e.inv.left d.some)
    let f := PureProj.chartMap _ p h (SmoothProj.basic i.val)
    have : IsDominant f := ⟨dense_iff_inter_open.mpr (by
      rintro S hS ⟨x,hx⟩
      obtain ⟨j,y,rfl⟩ := (PureEmbedded.opens h a b).exists_eq x
      let g := PureProj.chartMap _ p h (SmoothProj.basic j.val)
      have := PureEmbedded.side j.prop
      obtain ⟨z,hz,v,rfl⟩ := PureEmbedded.meets h i.prop j.prop
      have r : Dense (g ⁻¹' range f) := (f.opensRange.isOpen.preimage g.continuous).dense ⟨v,hz⟩
      obtain ⟨t,ht,k⟩ := dense_iff_inter_open.mp r (g ⁻¹' S) (hS.preimage g.continuous) ⟨y,hx⟩
      exact ⟨g t,ht,k⟩)⟩
    have := PureEmbedded.side i.prop
    have : AlgebraicGeometry.IsReduced U.left := PureEmbedded.reduced h a b
    have t := ((IrreducibleSpace.isIrreducible_univ _).image f f.continuous.continuousOn).closure
    rw [image_univ,f.denseRange.closure_eq] at t
    have : PreirreducibleSpace U.left := ⟨t.2⟩
    have : IrreducibleSpace U.left := ⟨⟨e.inv.left d.some⟩⟩
    have : AlgebraicGeometry.IsIntegral (PureProjective.scheme n).left :=
      isIntegral_of_irreducibleSpace_of_isReduced U.left
    exact AlgebraicGeometry.IsIntegral.of_isIso e.hom.left
end SharpPeriods.DeligneNaturalFamily


end

/-! ## Functoriality for inhabited and empty standard models -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNaturalFamily
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap DeligneArrows
open DeligneFamilies (PureAt)
open DeligneExceptional (Model)
open DeligneTerms (Pure)
variable (A B:Family K)


open DeligneFamilyModel (Presentation)
open DeligneMarkedModel (Eligible)
open DeligneProjectiveCurves (ClassicalFibers)
variable {A B} (T:Presentation A B)
open DeligneMarked DeligneExceptional RelativeBetti
variable {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
   [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
   {M:Mark X} {N:Mark Y} {R:Model X} {P:Model Y} (L:R.Large M) (V:P.Large N)

theorem point (a:DeligneProjectiveCurves.Standard P.Y) (f:Y⟶X)
    (s:MapsTo (along f) N M) (k:ℕ) :
    (L.result k).Maps (V.result k) (pull k (arrow f s)) := by
  by_cases e : Nonempty P.Y.left
  · have := integral a e
    exact DeligneUniqueModification.natural L V f s k
  have t : (range (along f)).Finite := by
    refine (P.fin.image (along f)).subset ?_
    rintro _ ⟨y,rfl⟩
    refine ⟨y,?_,rfl⟩
    by_contra h
    obtain ⟨x,_,_⟩ := P.outside y h
    exact e ⟨origin x⟩
  cases k with
  | zero => exact DeligneCurveDegrees.simple _ _ _ (fun _ h => integral_pull _ _ h)
  | succ k =>
    refine ⟨fun _ h => RationalHodge.integral _ (integral_pull _ _ h),?_,?_⟩ <;>
      rw [DeligneUniqueModification.finite_image f s L.fin t (k+1) (Nat.succ_pos k)] <;> simp
end SharpPeriods.DeligneNaturalFamily


end

/-! ## Equality of geometric filtrations on every fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNaturalFamily
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap DeligneArrows
open DeligneFamilies (PureAt)
open DeligneExceptional (Model)
open DeligneTerms (Pure)
variable (A B:Family K)


open DeligneFamilyModel (Presentation)
open DeligneMarkedModel (Eligible)
open DeligneProjectiveCurves (ClassicalFibers)
variable {A B} (T:Presentation A B)
open DeligneReducedModification
variable {C D:Family K} [Eligible B] [Eligible D] [IsSeparated A.p.left] [IsSeparated C.p.left]
omit [Algebra.FiniteType ℂ K] in
theorem natural (V:Presentation C D) (f:Map C A) (k:ℕ) :
    Maps k f.arrow (mixed T k) (mixed V k) := by
  intro x
  rw [field,Map.computes]
  exact point (large T x) (large V x) (Eligible.standard x) (f.point x) (f.mapped (specMap x)) k

omit [Algebra.FiniteType ℂ K] in
theorem independent (V:Presentation A D) (k:ℕ) : mixed T k=mixed V k := by
  funext x
  apply DeligneExceptionalMaps.equal
  exact point (large T x) (large V x) (Eligible.standard x) (𝟙 _) (DeligneExceptionalMaps.same Subset.rfl) k

structure Claims : Prop where
  maps : ∀(K:Type) [CommRing K] [Algebra ℂ K] (A B C D:Family K) [Eligible B] [Eligible D]
    [IsSeparated A.p.left] [IsSeparated C.p.left] (T:Presentation A B) (V:Presentation C D)
    (f:Map C A) (k:ℕ), Maps k f.arrow (mixed T k) (mixed V k)
  unique : ∀(K:Type) [CommRing K] [Algebra ℂ K] (A B D:Family K) [Eligible B] [Eligible D]
    [IsSeparated A.p.left] (T:Presentation A B) (V:Presentation A D) (k:ℕ), mixed T k=mixed V k

theorem verified : Claims :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ T V => natural T V,
    fun _ _ _ _ _ _ _ _ _ T V => independent T V⟩
end SharpPeriods.DeligneNaturalFamily
