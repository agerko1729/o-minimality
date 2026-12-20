module

public import PeriodAlgebraicBundleActual
public import PeriodAlgebraicBundleInverse

@[expose] public section

/-! # A pullback with the intrinsic period identity and the covariant chain rule -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualPull
open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleSupportedPull (Computed)
open AlgebraicBundleSheaf (intrinsic gauss read)
open AlgebraicBundleActual (Actual image identity actual)
open GeometricPeriods (Pair Image)
open AlgebraicBundleInverse (Inverse sections at' Parallel)
open GeometricComparison (Compatible)
open RelativeBetti.Geometric (Supports Partition)
open AlgebraicBundleSupportedAtlas (Around)
attribute [local instance] AlgebraicBundleIntrinsic.compact
variable {X Y:Schemes.Space} [Smooth X.hom] [Smooth Y.hom] {P:Pair Y} {Q:Pair X}
  [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
  [LocallyOfFiniteType Q.p.left] [IsSeparated Q.p.left] {f:X⟶Y} (C:GeometricComparison.Compatible P Q f)

open LocalPeriods.LocalClass (values)
def Periods (k:Inverse f (intrinsic P) ≅ intrinsic Q) :=
  ∀ (U:X.left.Opens) (V:Y.left.Opens) (i:U≤f.left ⁻¹ᵁ V) (w:Γ(intrinsic P,V))
    (x:Schemes.Point X), Schemes.origin x∈U → ∀a:Q.cycles x,
      values (read Q.p Q.i Q.degree U (at' (sections f k) i w)) x a=
        values (read P.p P.i P.degree V w) (Schemes.along f x) (C.toCycle x a)
def Pulls := ∃!k,Periods C k ∧ Parallel f (gauss Q) (gauss P) k

theorem agrees (p:Computed P) (q:Computed Q) (k:Inverse f (intrinsic P) ≅ intrinsic Q) :
    Periods C k ↔ AlgebraicBundleInverse.Agrees f C (image P p 0) (image Q q 0) k := by
  have hp (V:Y.left.Opens) (w:Γ(intrinsic P,V)) x (hx:Schemes.origin x∈V) b :
      (image P p 0).period w x b=values (read P.p P.i P.degree V w) x b :=
    identity P p 0 V w x hx b
  have hq (U:X.left.Opens) (w:Γ(intrinsic Q,U)) x (hx:Schemes.origin x∈U) b :
      (image Q q 0).period w x b=values (read Q.p Q.i Q.degree U w) x b :=
    identity Q q 0 U w x hx b
  constructor
  · intro h U V i w x hx a
    exact (hq U _ _ hx a).trans ((h U V i w x hx a).trans (hp V w (Schemes.along f x) (i hx) (C.toCycle x a)).symm)
  intro h U V i w x hx a
  exact (hq U _ _ hx a).symm.trans ((h U V i w x hx a).trans (hp V w (Schemes.along f x) (i hx) (C.toCycle x a)))

theorem inverse (p:Computed P) (q:Computed Q) : Pulls C := by
  obtain ⟨e,he,ue⟩ := AlgebraicBundleInverse.geometric f C (image P p 0) (image Q q 0)
    (AlgebraicBundleActual.quasi Q q 0) (AlgebraicBundleActual.logarithmic P p 0)
  exact ⟨e,⟨(agrees C p q e).mpr he.1,he.2⟩,fun a h=>ue a ⟨(agrees C p q a).mp h.1,h.2⟩⟩

end SharpPeriods.AlgebraicBundleActualPull


end

/-! ## The restricted comparison after any further smooth base change -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualPull
open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleSupportedPull (Computed)
open AlgebraicBundleSheaf (intrinsic gauss read)
open AlgebraicBundleActual (Actual image identity actual)
open GeometricPeriods (Pair Image)
open AlgebraicBundleInverse (Inverse sections at' Parallel)
open GeometricComparison (Compatible)
open RelativeBetti.Geometric (Supports Partition)
open AlgebraicBundleSupportedAtlas (Around)
attribute [local instance] AlgebraicBundleIntrinsic.compact

variable {X Y:Schemes.Space} [Smooth X.hom] [Smooth Y.hom] [CompactSpace X.left] [CompactSpace Y.left]
    (P:Pair Y) [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] (u:X⟶Y) (a:Supports P.p P.i (range u.left))
abbrev restricted := GeometricStrata.change P.p P.i P.degree u a
local instance loc : LocallyOfFiniteType (restricted P u a).p.left :=
  inferInstanceAs (LocallyOfFiniteType (Schemes.pr₂ P.p u).left)
local instance sep : IsSeparated (restricted P u a).p.left := inferInstanceAs (IsSeparated (Schemes.pr₂ P.p u).left)
def cycles : GeometricComparison.Compatible P (restricted P u a) u where
  toCycle := GeometricStrata.lin P.p P.i P.degree u
  along γ _ _ h := (Schemes.base_travels P.p P.i P.degree u γ _ _).mp h
def Transfer := (∀ d:ℤ,Actual (restricted P u a) d) ∧ Pulls (cycles P u a)
theorem transfer (m:Around P.p P.i) : Transfer P u a := by
  have b := AlgebraicBundleSupportedPull.computes P m
  have c := AlgebraicBundleSupportedPull.changed P.p P.i P.degree u a m
  exact ⟨fun d=>actual _ c d,inverse _ b c⟩

def Universal := (∀ d:ℤ,Actual P d) ∧ ∀(X:Schemes.Space) [Smooth X.hom] [CompactSpace X.left]
    (f:X⟶Y),∃a:Supports P.p P.i (range f.left), Transfer P f a
theorem universal (h:Supports P.p P.i univ) (a:Around P.p P.i) : Universal P := by
  refine ⟨fun d=> AlgebraicBundleActual.supported P a d,fun T _ _ f=>?_⟩
  have g : Supports P.p P.i (range f.left) := fun W _ _ v _=>h W v (fun _ => mem_univ _)
  exact ⟨g,transfer P f g a⟩

end SharpPeriods.AlgebraicBundleActualPull


end

/-! ## Simultaneous universal period bases on smooth strata -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualPull
open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleSupportedPull (Computed)
open AlgebraicBundleSheaf (intrinsic gauss read)
open AlgebraicBundleActual (Actual image identity actual)
open GeometricPeriods (Pair Image)
open AlgebraicBundleInverse (Inverse sections at' Parallel)
open GeometricComparison (Compatible)
open RelativeBetti.Geometric (Supports Partition)
open AlgebraicBundleSupportedAtlas (Around)
attribute [local instance] AlgebraicBundleIntrinsic.compact

variable {X Y S T:Schemes.Space} (p:X⟶S) (i:Y⟶X)
    [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion i.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left] [LocallyOfFiniteType X.hom] [CompactSpace X.left]
attribute [local instance] AlgebraicBundleSupportedPull.loc AlgebraicBundleSupportedPull.sep
section
variable [Smooth T.hom] [CompactSpace T.left] (v:T⟶S) (a:Supports p i (range v.left))
def On := ∀k,Universal (GeometricStrata.change p i k v a)
theorem change (h:Around p i) : On p i v a := fun k=>
  universal (GeometricStrata.change p i k v a) (a.restricted p i v Subset.rfl)
    (AlgebraicBundleSupportedPull.base p i v h)
end

def Stratified := ∃D : Partition S univ,∀T∈D.pieces,∃h:Supports p i T.support, On p i T.enter h
theorem stratified (h:Around p i) : Stratified p i := by
  obtain ⟨D,hD⟩ := RelativeBetti.Geometric.partition ⊤ (RelativeBetti.Geometric.selectable p i)
  exact ⟨D,fun T hT => ⟨hD T hT,change p i T.enter (hD T hT) h⟩⟩

end SharpPeriods.AlgebraicBundleActualPull


end

/-! ## Universal comparison and actual completed classes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualPull
open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleSupportedPull (Computed)
open AlgebraicBundleSheaf (intrinsic gauss read)
open AlgebraicBundleActual (Actual image identity actual)
open GeometricPeriods (Pair Image)
open AlgebraicBundleInverse (Inverse sections at' Parallel)
open GeometricComparison (Compatible)
open RelativeBetti.Geometric (Supports Partition)
open AlgebraicBundleSupportedAtlas (Around)
attribute [local instance] AlgebraicBundleIntrinsic.compact

open AlgebraicBundleMotion (Supported)
open AlgSphere.Single (projection)
attribute [local instance] AlgebraicBundleSupportedAffine.finite AlgebraicBundleSupportedAffine.locally
    AlgebraicBundleSupportedAffine.sep
variable {K R:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [CommRing R]
    [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R] [Algebra.FiniteType ℂ R] (I:Ideal R)
theorem affine (p:Supported K (⊥:Ideal R)) (q:Supported K (⊥:Ideal (R⧸I))) :
    Stratified (projection K) (Schemes.cut I) :=
  stratified _ _ (AlgebraicBundleSupportedAffine.affineAround K I p q)

structure Claims : Prop where
  pull : ∀{X Y:Schemes.Space} [Smooth X.hom] [Smooth Y.hom] {P:Pair Y} {Q:Pair X}
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] [LocallyOfFiniteType Q.p.left] [IsSeparated Q.p.left]
    {f:X⟶Y} (C:GeometricComparison.Compatible P Q f),Computed P → Computed Q → Pulls C
  original : ∀ {X:Schemes.Space} [Smooth X.hom] [CompactSpace X.left] (P : Pair X)
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left], Supports P.p P.i univ → Around P.p P.i → Universal P
  partition : ∀ {X Y S:Schemes.Space} (p:X⟶S) (i:Y⟶X)
    [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion i.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left] [LocallyOfFiniteType X.hom] [CompactSpace X.left],
    Around p i → Stratified p i
  affine : ∀{K R:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [CommRing R]
    [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R] [Algebra.FiniteType ℂ R] (I:Ideal R),
    Supported K (⊥:Ideal R) → Supported K (⊥:Ideal (R⧸I)) → Stratified (projection K) (Schemes.cut I)
theorem verified : Claims where
  pull := @inverse
  original := @universal
  partition := @stratified
  affine := @affine

end SharpPeriods.AlgebraicBundleActualPull
