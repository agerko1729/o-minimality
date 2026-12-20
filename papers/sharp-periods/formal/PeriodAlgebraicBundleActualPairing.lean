module

public import PeriodAlgebraicBundleActualPairing.Pull

@[expose] public section

/-! # Functoriality of the intrinsic periods on a frontier partition -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualPairing
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleActualBase (family)
open AlgebraicBundleActualChange (restrict)
open AlgebraicBundleSheaf (intrinsic source read gauss)
open AlgebraicBundleRestriction (forward)
open AlgebraicBundleInverse (at' sections Inverse)
attribute [local instance] AlgebraicBundleActualBase.loc AlgebraicBundleActualBase.sep AlgebraicBundleActualSections.compact

attribute [local instance] AlgebraicBundleIntrinsic.compact
variable {S T:Space} [Smooth S.hom] [CompactSpace S.left] [Smooth T.hom] [CompactSpace T.left]
    (P:Pair S) [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] (u:T⟶S)
    (g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ P.p u) (pullMap P.p u P.i)))

open AlgebraicBundleSupportedAtlas (Around)
open RelativeBetti.Geometric (Supports Partition)
attribute [local instance] loc sep
theorem basis (h:Around P.p P.i) : Pulls P u g :=
  pulls P u g (AlgebraicBundleSupportedPull.computes P h)
    (AlgebraicBundleSupportedPull.computes _ (AlgebraicBundleSupportedPull.base P.p P.i u h))
def Universal := (∀d:ℤ, AlgebraicBundleActual.Actual P d) ∧
    ∀ (T:Space) [Smooth T.hom] [CompactSpace T.left] (u:T⟶S),
      ∃g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ P.p u) (pullMap P.p u P.i)),Pulls P u g
theorem universal (m:Supports P.p P.i univ) (h:Around P.p P.i) : Universal P := by
  refine ⟨AlgebraicBundleActual.supported P h,fun T _ _ u=>?_⟩
  let g := (RelativeBetti.Local.invariant _ _ (m.restricted P.p P.i u (subset_univ _))).stable
  exact ⟨g,basis P u g h⟩

end SharpPeriods.AlgebraicBundleActualPairing


end

/-! ## The initial restriction and subsequent base changes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualPairing
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleActualBase (family)
open AlgebraicBundleActualChange (restrict)
open AlgebraicBundleSheaf (intrinsic source read gauss)
open AlgebraicBundleRestriction (forward)
open AlgebraicBundleInverse (at' sections Inverse)
attribute [local instance] AlgebraicBundleActualBase.loc AlgebraicBundleActualBase.sep AlgebraicBundleActualSections.compact
variable {X Y S T:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left] (k:ℕ) [Smooth T.hom] [CompactSpace T.left]
    (u:T⟶S) (g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ p u) (pullMap p u i)))
variable [LocallyOfFiniteType p.left] [IsSeparated p.left]

open AlgebraicBundleSupportedAtlas (Around)
open RelativeBetti.Geometric (Supports Partition)
def Outcome := (∃!m:Map p i k u,Correct m) ∧ Universal (family p i k u g)
def On (R:Set S.left) := ∀(T:Space) [Smooth T.hom] [CompactSpace T.left]
  (u:T⟶S), range u.left⊆R → ∃g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ p u) (pullMap p u i)),
    ∀k,Outcome p i k u g
theorem subset (h:Around p i) {R:Set S.left} (a:Supports p i R) : On p i R := by
  intro T _ _ u hu
  have v := a.restricted p i u hu
  let g := (RelativeBetti.Local.invariant _ _ v).stable
  have b := AlgebraicBundleSupportedPull.base p i u h
  refine ⟨g,fun k=>?_⟩
  have m := AlgebraicBundleSupportedPull.computes (family p i k u g) b
  exact ⟨comparison m,universal _ v b⟩
def Stratified := ∃U:Partition S univ,∀T∈U.pieces, Supports p i T.support ∧ On p i T.support
theorem all (h:Around p i) : Stratified p i := by
  obtain ⟨D,hD⟩ := RelativeBetti.Geometric.partition ⊤ (RelativeBetti.Geometric.selectable p i)
  exact ⟨D,fun T hT=>⟨hD T hT,subset p i h (hD T hT)⟩⟩

end SharpPeriods.AlgebraicBundleActualPairing


end

/-! ## The comparison and its functoriality on actual scheme modules -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualPairing
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundle (RegularSingular)
open AlgebraicBundleActualChange (Adapted)
open GeometricPeriods (Image Pair)
open AlgebraicBundleSupportedPull (Computed)
open LocalClass (Representative Presents values)
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleActualBase (family)
open AlgebraicBundleActualChange (restrict)
open AlgebraicBundleSheaf (intrinsic source read gauss)
open AlgebraicBundleRestriction (forward)
open AlgebraicBundleInverse (at' sections Inverse)
attribute [local instance] AlgebraicBundleActualBase.loc AlgebraicBundleActualBase.sep AlgebraicBundleActualSections.compact

open AlgebraicBundleSupportedAtlas (Around)
attribute [local instance] loc sep AlgebraicBundleSupportedAffine.finite AlgebraicBundleSupportedAffine.locally
    AlgebraicBundleSupportedAffine.sep
open AlgebraicBundleMotion (Supported)
open AlgSphere.Single (projection)
variable {K R:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [CommRing R]
    [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R] [Algebra.FiniteType ℂ R] (I:Ideal R)
theorem affine (p:Supported K (⊥:Ideal R)) (q:Supported K (⊥:Ideal (R⧸I))) :
    Stratified (projection K) (Schemes.cut I) :=
  all _ _ (AlgebraicBundleSupportedAffine.affineAround K I p q)

structure Claims : Prop where
  map : ∀{X Y S T:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    {p:X⟶S} {i:Y⟶X} [IsClosedImmersion i.left] {k:ℕ} [Smooth T.hom] [CompactSpace T.left]
    {u:T⟶S} {g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ p u) (pullMap p u i))}
    [LocallyOfFiniteType p.left] [IsSeparated p.left], Computed (family p i k u g) → ∃!m:Map p i k u,Correct m
  iso : ∀{S T:Space} [Smooth S.hom] [CompactSpace S.left] [Smooth T.hom] [CompactSpace T.left]
    (P:Pair S) [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] (u:T⟶S)
    (g:RelativeBetti.Local.Stable (RelativeBetti.family (pr₂ P.p u) (pullMap P.p u P.i))),
    Computed P → Computed (changed P u g) → Pulls P u g
  strata : ∀{X Y S:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    (p:X⟶S) (i:Y⟶X) [IsClosedImmersion i.left] [LocallyOfFiniteType p.left] [IsSeparated p.left],
    Around p i → Stratified p i
  affine : ∀{K R:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [CommRing R]
    [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R] [Algebra.FiniteType ℂ R] (I:Ideal R),
    Supported K (⊥:Ideal R) → Supported K (⊥:Ideal (R⧸I)) → Stratified (projection K) (Schemes.cut I)
theorem verified : Claims where
  map := @comparison
  iso := @pulls
  strata := @all
  affine := @affine

end SharpPeriods.AlgebraicBundleActualPairing
