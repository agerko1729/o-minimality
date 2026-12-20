module

public import PeriodAlgebraicBundleSupportedAffine
public import PeriodGeometricStrata.Family

@[expose] public section

/-! # Cartesian maps of pairs and affine restriction -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportedPull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes LocalPeriods
open scoped Topology Schemes AlgebraicGeometry
open AlgebraicBundleSupportedAtlas
variable {S T U X Y Z W X' Y' : Space}

structure Step (p:X⟶S) (i:Y⟶X) (q:Z⟶T) (g:W⟶Z) (v:T⟶S) where
  proj : Z⟶X
  rel : W⟶Y
  absolute : IsPullback proj.left q.left p.left v.left
  relative : IsPullback rel.left (g≫q).left (i≫p).left v.left
  pair : g≫proj=rel≫i

def step (p:X⟶S) (i:Y⟶X) (v:T⟶S) : Step p i (pr₂ p v) (pullMap p v i) v :=
  ⟨pr₁ p v,pr₁ (i≫p) v,IsPullback.of_hasPullback _ _,by rw [pullMap_snd];exact IsPullback.of_hasPullback _ _,
    pullMap_fst p v i⟩

namespace Step
variable {p:X⟶S} {i:Y⟶X} {q:Z⟶T} {g:W⟶Z} {v:T⟶S}
    {r:X'⟶U} {j:Y'⟶X'} {u:U⟶T}

variable (h:Step p i q g v)
theorem slot : h.proj≫p=q≫v := Over.OverMorphism.ext h.absolute.w
theorem mark : h.rel≫i≫p=(g≫q)≫v := Over.OverMorphism.ext h.relative.w

def paste (e:Step q g r j u) : Step p i r j (u≫v) :=
  ⟨e.proj≫h.proj,e.rel≫h.rel,e.absolute.paste_horiz h.absolute,
    e.relative.paste_horiz h.relative,by rw [←Category.assoc,e.pair,Category.assoc,h.pair,Category.assoc]⟩

include h in
theorem factor (e:Step p i r j (u≫v)) : Nonempty (Step q g r j u) := by
  obtain ⟨b,hb,hb'⟩ := exists_ h.absolute e.proj (r≫u) (by rw [Category.assoc,e.slot])
  obtain ⟨a,ha,ha'⟩ := exists_ h.relative e.rel ((j≫r)≫u) (by rw [Category.assoc,e.mark])
  refine ⟨⟨b,a,?_,?_,?_⟩⟩
  · have k : IsPullback (b.left≫h.proj.left) r.left p.left (u.left≫v.left) := by
      change IsPullback (b≫h.proj).left _ _ _
      rw [hb]
      exact e.absolute
    exact k.of_right (congrArg Over.Hom.left hb') h.absolute
  · have k : IsPullback (a.left≫h.rel.left) (j≫r).left (i≫p).left (u.left≫v.left) := by
      change IsPullback (a≫h.rel).left _ _ _
      rw [ha]
      exact e.relative
    exact k.of_right (congrArg Over.Hom.left ha') h.relative
  apply unique h.absolute
  · rw [Category.assoc,hb,e.pair,Category.assoc,h.pair,←Category.assoc a,ha]
  rw [Category.assoc,hb',Category.assoc,ha',Category.assoc]

end Step

end SharpPeriods.AlgebraicBundleSupportedPull


end

/-! ## Cartesian affine covers on a test patch -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportedPull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes LocalPeriods
open scoped Topology Schemes AlgebraicGeometry
open AlgebraicBundleSupportedAtlas
variable {S T U X Y Z W X' Y' : Space}

namespace Step
variable {K L:Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    {p:X⟶affine K} {i:Y⟶X} {q:Z⟶affine L} {g:W⟶Z} {u:K→ₐ[ℂ]L}
    (h:Step p i q g (specMap u)) {m:ℕ} (C:Cover X m)
instance : IsAffineHom h.proj.left := by
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P:=@IsAffineHom)
    h.absolute.flip (inferInstanceAs (IsAffineHom (specMap u).left))

def chart (j:Fin m) : Chart Z :=
  Chart.fromOpen _ ((isAffineOpen_opensRange (C.chart j).enter.left).preimage h.proj.left)
theorem support (j:Fin m) : (h.chart C j).support=h.proj.left ⁻¹' (C.chart j).support :=
  Chart.support_open_eq _ _
def cover : Cover Z m where
  chart := h.chart C
  covers z := by
    obtain ⟨j,hj⟩ := C.covers (h.proj.left z)
    exact ⟨j,(h.support C j).superset hj⟩
def covered : CoverMap p i C q g (h.cover C) u :=
  ⟨h.proj,h.rel,h.slot,h.pair,fun j=>(h.support C j).subset⟩
theorem cartesian : Cartesian (h.covered C) := ⟨h.absolute,h.relative,h.support C⟩

end Step

end SharpPeriods.AlgebraicBundleSupportedPull


end

/-! ## Supported local diagrams after arbitrary base changes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportedPull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes LocalPeriods
open scoped Topology Schemes AlgebraicGeometry
open AlgebraicBundleSupportedAtlas
variable {S T U X Y Z W X' Y' : Space}
variable {p:X⟶S} {i:Y⟶X} {q:Z⟶T} {g:W⟶Z} {v:T⟶S}
    {r:X'⟶U} {j:Y'⟶X'} {u:U⟶T}

namespace Step
variable (h:Step p i q g v) (P:Patch S) (Q:Patch T)
variable [LocallyOfFiniteType q.left] [IsSeparated q.left] [IsClosedImmersion g.left]
include h in
theorem diagram (t:P.ring→ₐ[ℂ]Q.ring) (he:specMap t ≫ P.enter=Q.enter≫v)
    (A:Atlas p i P) (a:Admits A) : ∃B:Atlas q g Q,Admits B := by
  have l : Step p i (Q.projection q) (Q.mark q g) (specMap t ≫ P.enter) := by
    rw [he]
    exact h.paste (step q g Q.enter)
  obtain ⟨b⟩ := (step p i P.enter).factor l
  let C := b.cover A.cover
  have fin := locallyFinite (Q.projection q)
  have sep := separated (Q.projection q)
  let J := C.regions (Q.mark q g)
  let B : Atlas q g Q := ⟨A.count,C,J,J.layout _⟩
  exact ⟨B,(b.cartesian A.cover).good A.regions J a⟩

variable [LocallyOfFiniteType T.hom]
include h in
theorem around (a:Around p i) : Around q g := by
  intro x
  obtain ⟨P,hP,A,hx,hA⟩ := a (v.left x)
  let O := v.left ⁻¹' range P.enter.left
  have := hP
  have ho : IsOpen O := (IsOpenImmersion.isOpen_range P.enter.left).preimage v.left.continuous
  obtain ⟨_,⟨R,hR,rfl⟩,hx',he⟩ := T.left.isBasis_affineOpens.exists_subset_of_mem_open (show x∈O from hx) ho
  let B := Chart.fromOpen R hR
  have hb : x∈B.support := (Chart.support_open_eq R hR).superset hx'
  obtain ⟨e,_⟩ := hb
  have : Nontrivial B.ring := (show PrimeSpectrum B.ring from e).nontrivial
  let Q : Patch T := ⟨B.ring,B.enter⟩
  have hs : range (Q.enter≫v).left ⊆ range P.enter.left := by
    rintro _ ⟨w,rfl⟩
    exact he ((Chart.support_open_eq R hR).subset (mem_range_self w))
  let t := algebraMapOf (lift P.enter (Q.enter≫v) hs)
  obtain ⟨J,hJ⟩ := h.diagram P Q t (by rw [show t=algebraMapOf _ from rfl,spec_recover,lift_fac]) A hA
  exact ⟨Q,B.opened,J,(Chart.support_open_eq R hR).superset hx',hJ⟩
end Step

end SharpPeriods.AlgebraicBundleSupportedPull


end

/-! ## One finite partition in every cohomological degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportedPull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes LocalPeriods
open scoped Topology Schemes AlgebraicGeometry
open AlgebraicBundleSupportedAtlas
variable {S T U X Y Z W X' Y' : Space}

open GeometricStrata RelativeBetti.Geometric
open AlgebraicBundleSheaf (IsoClaim)
def Computed [Smooth S.hom] (P : GeometricPeriods.Pair S)
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] :=
  (∀d:ℤ,IsoClaim (GeometricGlobal.image P d)) ∧
    ∀D : GeometricPeriods.Image P,AlgebraicBundle.RegularSingular D.F → IsoClaim D

theorem computes [Smooth S.hom] (P : GeometricPeriods.Pair S)
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] (h:Around P.p P.i) : Computed P :=
  AlgebraicBundleSupportedAtlas.verified.comparison h

variable (p:X⟶S) (i:Y⟶X)
    [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion i.left]
theorem base [LocallyOfFiniteType T.hom] (v:T⟶S) (h:Around p i) :
    Around (pr₂ p v) (pullMap p v i) := (step p i v).around h

variable [LocallyOfFiniteType S.hom] [CompactSpace S.left] [LocallyOfFiniteType X.hom] [CompactSpace X.left]
section
variable [Smooth T.hom] [CompactSpace T.left] (k:ℕ) (v:T⟶S) (a:Supports p i (range v.left))
local instance loc : LocallyOfFiniteType (change p i k v a).p.left := inferInstanceAs (LocallyOfFiniteType (pr₂ p v).left)
local instance sep : IsSeparated (change p i k v a).p.left := inferInstanceAs (IsSeparated (pr₂ p v).left)
abbrev On := Computed (change p i k v a)
theorem changed (h:Around p i) : On p i k v a :=
  computes _ (base p i v h)
end
attribute [local instance] loc sep
def Stratified := ∃D : Partition S univ,∀T∈D.pieces,∃h:Supports p i T.support,
    ∀k,On p i k T.enter h
theorem stratified (h:Around p i) : Stratified p i := by
  obtain ⟨D,hD⟩ := RelativeBetti.Geometric.partition ⊤ (selectable p i)
  exact ⟨D,fun T hT => ⟨hD T hT,fun k=>changed p i k T.enter (hD T hT) h⟩⟩

end SharpPeriods.AlgebraicBundleSupportedPull


end

/-! ## The family before and after smooth stratification -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportedPull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes LocalPeriods
open scoped Topology Schemes AlgebraicGeometry
open AlgebraicBundleSupportedAtlas
variable {S T U X Y Z W X' Y' : Space}

open AlgebraicBundleMotion (Supported)
open AlgSphere.Single (projection)
attribute [local instance] AlgebraicBundleSupportedAffine.finite AlgebraicBundleSupportedAffine.locally
    AlgebraicBundleSupportedAffine.sep
variable (K : Type) [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {R : Type} [CommRing R] [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R] [Algebra.FiniteType ℂ R]
    (I : Ideal R)
theorem affineStrata (p : Supported K (⊥:Ideal R)) (q : Supported K (⊥ : Ideal (R⧸I))) :
    Stratified (projection K) (cut I) :=
  stratified _ _ (AlgebraicBundleSupportedAffine.affineAround K I p q)

structure Claims : Prop where
  pull : ∀{S T X Y:Space} (p:X⟶S) (i:Y⟶X)
    [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion i.left]
    [LocallyOfFiniteType T.hom] (v:T⟶S),Around p i → Around (pr₂ p v) (pullMap p v i)
  partition : ∀{S X Y:Space} (p:X⟶S) (i:Y⟶X)
    [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion i.left]
    [LocallyOfFiniteType S.hom] [CompactSpace S.left] [LocallyOfFiniteType X.hom] [CompactSpace X.left],
    Around p i → Stratified p i
  affine : ∀(K R : Type) [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    [CommRing R] [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R] [Algebra.FiniteType ℂ R]
    (I : Ideal R), Supported K (⊥:Ideal R) → Supported K (⊥:Ideal (R⧸I)) →
      Stratified (projection K) (cut I)
theorem verified : Claims where
  pull := @base
  partition := @stratified
  affine := fun K R _ _ _ _ _ _ _ _ I p q => affineStrata K (R:=R) I p q

end SharpPeriods.AlgebraicBundleSupportedPull
