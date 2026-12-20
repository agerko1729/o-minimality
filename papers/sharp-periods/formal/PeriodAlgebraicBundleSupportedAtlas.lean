module

public import PeriodAlgebraicBundleSupportChange
public import PeriodAlgebraicBundleIntersections
public import PeriodLocalPeriods.Adapt

@[expose] public section

/-! # Universal property of Cartesian diagrams of affine charts -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportedAtlas
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes
open AlgebraicBundleSupportChange (ground Pushout)
open AlgebraicBundleMotion (Supported)
open scoped Topology Schemes AlgebraicGeometry
variable {X Y Z W T : Space}
variable {a : X ⟶ Y} {b : X ⟶ Z} {e : Y ⟶ W} {d : Z ⟶ W}
  (h : IsPullback a.left b.left e.left d.left)
include h
theorem unique (x y : T⟶X) (u : x≫a=y≫a) (v : x≫b=y≫b) : x=y :=
  Over.OverMorphism.ext (h.hom_ext (congrArg Over.Hom.left u) (congrArg Over.Hom.left v))
theorem exists_ (u:T⟶Y) (v:T⟶Z) (p : u≫e=v≫d) : ∃ x:T⟶X,x≫a=u ∧ x≫b=v := by
  have he : u.left≫e.left=v.left≫d.left := congrArg Over.Hom.left p
  let s := h.lift u.left v.left he
  have hs : s ≫ a.left=u.left := h.lift_fst ..
  have ht : s ≫ b.left=v.left := h.lift_snd ..
  have hg : s≫X.hom=T.hom := by rw [← Over.w a,← Category.assoc,hs,Over.w]
  exact ⟨Over.homMk s hg,Over.OverMorphism.ext hs,Over.OverMorphism.ext ht⟩

end SharpPeriods.AlgebraicBundleSupportedAtlas


end

/-! ## An intersection of cover members under pullback -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportedAtlas
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes
open AlgebraicBundleSupportChange (ground Pushout)
open AlgebraicBundleMotion (Supported)
open scoped Topology Schemes AlgebraicGeometry
variable {X Y Z W T : Space}
variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] {m : ℕ}
    {p : X ⟶ affine K} {f : Y ⟶ X} {C : Cover X m}
    {q : Z ⟶ affine L} {g : W ⟶ Z} {D : Cover Z m} {u : K→ₐ[ℂ]L}
    (h : CoverMap p f C q g D u)
structure Cartesian : Prop where
  absolute : IsPullback h.proj.left q.left p.left (specMap u).left
  relative : IsPullback h.rel.left (g ≫ q).left (f ≫ p).left (specMap u).left
  cover : ∀i,(D.chart i).support=h.proj.left ⁻¹' (C.chart i).support
namespace Cartesian
variable {h} (e : Cartesian h) (A : Regions C f) (B : Regions D g) (i : Cech.Index m)
include e in
theorem intersection (a : T⟶affine (A i).ring) (b:T⟶affine L)
    (k : a ≫ (A i).into ≫ p = b ≫ specMap u) :
    ∃! t:T⟶affine (B i).ring, t ≫ h.lift A B i=a ∧ t ≫ (B i).into ≫ q=b := by
  obtain ⟨x,hx,hx'⟩ := exists_ e.absolute (a ≫ (A i).into) b (by rw [Category.assoc,k])
  have xy : ∃t:T⟶affine (B i).ring,t ≫ (B i).into=x := by
    apply (B i).universal
    · rintro _ ⟨z,rfl⟩
      apply (D.mem_section _ _).mpr
      intro j hj
      rw [e.cover j]
      change (x ≫ h.proj).left z ∈ (C.chart j).support
      rw [hx]
      exact (C.mem_section _ _).mp ((A i).inside (mem_range_self (a.left z))) j hj
    intro hr
    obtain ⟨w,hw⟩ := (A i).factors hr
    obtain ⟨y,hy,hy'⟩ := exists_ e.relative (a ≫ w) b (by rw [Category.assoc,← Category.assoc w,hw,k])
    refine ⟨y,unique e.absolute _ _ ?_ ?_⟩
    · rw [Category.assoc,h.pair,← Category.assoc,hy,Category.assoc,hw,hx]
    rw [Category.assoc,hy',hx']
  obtain ⟨t,ht⟩ := xy
  have hu : t ≫ h.lift A B i=a := by
    apply A.inject
    rw [Category.assoc,h.lift_fac,← Category.assoc,ht,hx]
  refine ⟨t,⟨hu,by rw [← Category.assoc,ht,hx']⟩,fun y ⟨hy,hq⟩ => ?_⟩
  apply B.inject
  rw [ht]
  apply unique e.absolute
  · rw [Category.assoc,← h.lift_fac,← Category.assoc,hy,hx]
  rw [Category.assoc,hq,hx']
end Cartesian

end SharpPeriods.AlgebraicBundleSupportedAtlas


end

/-! ## Contravariance of the Cartesian affine square -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportedAtlas
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes
open AlgebraicBundleSupportChange (ground Pushout)
open AlgebraicBundleMotion (Supported)
open scoped Topology Schemes AlgebraicGeometry
variable {X Y Z W T : Space}
variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] {m : ℕ}
    {p : X ⟶ affine K} {f : Y ⟶ X} {C : Cover X m}
    {q : Z ⟶ affine L} {g : W ⟶ Z} {D : Cover Z m} {u : K→ₐ[ℂ]L}
    (h : CoverMap p f C q g D u)
abbrev Good (A : Regions C f) (p : X ⟶ affine K) :=
  ∀i,Supported K ((A.covering p).ideal i)
namespace Cartesian
variable {h} (e : Cartesian h) (A : Regions C f) (B : Regions D g) (i : Cech.Index m)
abbrev hom : (A.covering p).ring i→ₐ[ℂ](B.covering q).ring i := h.ring A B i
include e
theorem inverse (R : Type) [CommRing R] [Algebra ℂ R] (a : (A i).ring→ₐ[ℂ]R) (b : L→ₐ[ℂ]R)
    (t : a.comp (A.base p i)=b.comp u) :
    ∃! w:(B i).ring→ₐ[ℂ]R,w.comp (h.ring A B i)=a ∧ w.comp (B.base q i)=b := by
  have hm : specMap a ≫ (A i).into ≫ p=specMap b ≫ specMap u := by
    have he := congrArg specMap t
    simpa only [spec_comp,Regions.base,spec_recover] using he
  obtain ⟨r,⟨hr,hs⟩,hu⟩ := e.intersection A B i (specMap a) (specMap b) hm
  refine ⟨algebraMapOf r,⟨?_,?_⟩,fun x ⟨hx,hy⟩ => ?_⟩
  · apply spec_inj
    rw [spec_comp,spec_recover,CoverMap.ring,spec_recover,hr]
  · apply spec_inj
    rw [spec_comp,spec_recover,Regions.base,spec_recover,hs]
  apply spec_inj
  rw [spec_recover]
  apply hu
  constructor
  · simpa only [spec_comp,CoverMap.ring,spec_recover] using congrArg specMap hx
  simpa only [spec_comp,Regions.base,spec_recover] using congrArg specMap hy
theorem pushout : Pushout (A:=(A.covering p).ring i) (B:=(B.covering q).ring i) u (hom (h:=h) A B i) :=
  ⟨h.ring_base A B i,fun R _ _ a b t=>e.inverse A B i R a b t⟩
theorem good (a : Good A p) : Good B q :=
  fun i => AlgebraicBundleSupportChange.push _ _ (e.pushout A B i) (a i)
end Cartesian

end SharpPeriods.AlgebraicBundleSupportedAtlas


end

/-! ## A supported cover survives arbitrary algebraic patch changes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportedAtlas
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes
open AlgebraicBundleSupportChange (ground Pushout)
open AlgebraicBundleMotion (Supported)
open scoped Topology Schemes AlgebraicGeometry
variable {X Y Z W T : Space}
open LocalPeriods
variable {S : Space} {p : X⟶S} {i : Y⟶X} {V U : Patch S}
  (w : Patch.Map V U) (A : Atlas p i U)
def Admits := Good A.regions (U.projection p)
theorem pullback : Cartesian (w.covered p A.cover i) := by
  refine ⟨w.pullback p,?_,w.support p A.cover⟩
  rw [show V.mark p i ≫ V.projection p=V.projection (i ≫ p) from pullMap_snd _ _ _,
    show U.mark p i ≫ U.projection p=U.projection (i ≫ p) from pullMap_snd _ _ _]
  exact w.pullback (i ≫ p)
variable [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion i.left]
theorem admits (E : AffineRings.Affine V.ring) (h : Admits A) : Admits (w.atlas A E) :=
  (pullback w A).good A.regions (w.regions A) h

def Around (p : X⟶S) (i : Y⟶X) := ∀x : S.left,∃(U : Patch S) (_ : IsOpenImmersion U.enter.left)
    (A : Atlas p i U),x∈Set.range U.enter.left ∧ Admits A

end SharpPeriods.AlgebraicBundleSupportedAtlas


end

/-! ## Comparison on a given supported affine atlas -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportedAtlas


open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech AlgebraicBundleBase
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundle GeometricDiagram AlgebraicBundleClasses
open AlgebraicBundleSmooth (data coordinates computes)
variable {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    (D : GeometricPeriods.Image P) (C : Chart D.M) [Nontrivial C.ring]
    (A : LocalPeriods.Atlas P.p P.i (AlgebraicBundleClasses.test D C)) (hD : RegularSingular D.F)
attribute [local instance] AlgebraicBundleSmooth.modules
open AlgebraicBundleCovariant
theorem chart (h : Admits A) : Bijective (sections D C A hD) := by
  let T := data D C A
  let Q := Embeddings.generators T
  let V := model D C A hD
  have he := AlgebraicBundleSmooth.models P (terms A) (layout A) (Op.chart C.U).enter
    (paths A (stable P)) (patch A) P.degree
  exact C.frame.equivFun.symm.bijective.comp (AlgebraicBundleClosed.comparison Q (plain _ _) (coordinates D C)
    V (AlgebraicBundleEnvelope.supported Q h) he)

include hD in
theorem comparison (h : Admits A) : ∃!e : A.Classes P.degree ≃ₗ[C.ring] C.sections,
    AlgebraicBundleCovariant.Identifies D C A e.toLinearMap := by
  let v := LinearEquiv.ofBijective (sections D C A hD) (chart D C A hD h)
  refine ⟨v,⟨period D C A hD,covariant D C A hD,differential D C A hD,split D C A hD⟩,fun e he => ?_⟩
  apply LinearEquiv.ext
  exact fun w => AlgebraicBundleSmooth.separates D C A w (he.1 w) (AlgebraicBundleCovariant.period D C A hD w)



end SharpPeriods.AlgebraicBundleSupportedAtlas


end

/-! ## Comparison on the entire base from supported affine atlases -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSupportedAtlas

open CategoryTheory AlgebraicGeometry LocalPeriods LocalPeriods.LocalClass AlgebraicBundle
open scoped Topology Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundleSheaf (IsoClaim)
variable {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
    (D : GeometricPeriods.Image P) (hr : RegularSingular D.F)
attribute [local instance] AlgebraicBundleIntrinsic.compact
include hr in
theorem isomorphism (h : Around P.p P.i) : IsoClaim D := by
  apply AlgebraicBundleReduced.isomorphism D hr
  intro W x hx
  obtain ⟨U,hU,A,ha,hA⟩ := h x
  have := hU
  obtain ⟨T,hT,hW⟩ := AlgebraicBundle.shrink D.M (W ⊓ U.enter.left.opensRange) x ⟨hx,ha⟩
  have hI : Nontrivial T.ring := AlgebraicBundleClasses.nonempty D T hT
  let V := AlgebraicBundleClasses.test D T
  have e : Set.range V.enter.left ⊆ Set.range U.enter.left := by
    rw [show Set.range V.enter.left=(T.U.val : Set S.left) from T.U.property.range_fromSpec]
    exact hW.trans inf_le_right
  let w := V.submap U e
  let E := AffineRings.affine V.ring
  let B := w.atlas A E
  exact ⟨T,hI,hT,hW.trans inf_le_left,B,chart D T B hr (admits w A E hA)⟩

structure Claims : Prop where
  comparison : ∀ {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left], Around P.p P.i →
      (∀ d : ℤ,IsoClaim (GeometricGlobal.image P d)) ∧
      ∀D : GeometricPeriods.Image P, RegularSingular D.F → IsoClaim D
  base : ∀ {S X Y : Schemes.Space} {p : X⟶S} {i : Y⟶X}
    [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion i.left]
    {V U : Patch S} (w : Patch.Map V U) (A : Atlas p i U) (E : AffineRings.Affine V.ring),
    Admits A → Admits (w.atlas A E)
theorem verified : Claims where
  comparison h := ⟨fun d=>isomorphism _ (GeometricGlobal.regular _ d) h, fun D hr=>isomorphism D hr h⟩
  base w A E h := admits w A E h

end SharpPeriods.AlgebraicBundleSupportedAtlas
