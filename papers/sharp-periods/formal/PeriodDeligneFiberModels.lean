module

public import PeriodDeligneCechWeights
public import PeriodDelignePushout

@[expose] public section

/-! # Passage to the absolute complex of a geometric fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiberModels
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase DeligneGeneric DeligneTerms
open AlgebraicBundleCech (diagram)
open DeligneCechWeights (levels)
open scoped AffineRings Schemes
variable {K:Type} [CommRing K] [Algebra ℂ K] {m:ℕ} {X Y Z W:Space} {i:Y⟶X}
   {p:X⟶affine K} {C:Cover X m} {g:W⟶Z} {D:Cover Z m}
   {x:K→ₐ[ℂ]ℂ}
variable {G:Diagram.Shape} {S:Rings K G} {T:Rings ℂ G} (v:Morphism x S T)
def forget : Morphism x S T.abs where
  map := v.map
  base j b := (v.base j b).trans (@IsScalarTower.algebraMap_apply ℂ ℂ (T.R j) _ _ _ _ (T.base j) (T.complex j) (T.tower j) (x b)).symm
  square := v.square
theorem pushed (h:DelignePushout.Universal v) : DelignePushout.Universal (forget v) := by
  cases T
  rename_i R r a b t f e
  have q : a=b := funext fun i => Algebra.algebra_ext _ _
    (@IsScalarTower.algebraMap_apply ℂ ℂ (R i) _ _ _ _ (b i) (a i) (t i))
  subst b
  exact h


abbrev toSite [∀j,Algebra.Smooth ℂ (T.R j)] (h:DelignePushout.Universal v) (E:T.Presentation) : Site S x where
  T := T
  E := E
  q := forget v
  cartesian := DelignePushout.cartesian _ (pushed v h)
  exact := DelignePushout.precise _ (pushed v h) (fun b => ⟨algebraMap ℂ K b,x.commutes b⟩)

end SharpPeriods.DeligneFiberModels


end

/-! ## The comparison on the original algebraic pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiberModels
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase DeligneGeneric DeligneTerms
open AlgebraicBundleCech (diagram)
open DeligneCechWeights (levels)
open scoped AffineRings Schemes
variable {K:Type} [CommRing K] [Algebra ℂ K] {m:ℕ} {X Y Z W:Space} {i:Y⟶X}
   {p:X⟶affine K} {C:Cover X m} {g:W⟶Z} {D:Cover Z m}
   {x:K→ₐ[ℂ]ℂ}
open DeligneIntrinsic (map)
attribute [local instance] DelignePairs.smooth DelignePairs.finite
variable [Pure Z] [Pure W] [IsClosedImmersion g.left]
    (t:CoverMap p i C (map Z) g D x) (r:AlgebraicBundleSupportedAtlas.Cartesian t)
    (A:Regions C i) (F:Regions D g) (E:AffineRings.Layout (F.covering (map Z)).cochains) (k:ℕ)

abbrev site : Site (diagram A p) x :=
  haveI : ∀j,Algebra.Smooth ℂ ((diagram F (map Z)).R j) := PureCech.complex_smooth F (map Z)
  toSite (DelignePushout.link t A F) (DelignePushout.geometric t A F r) (DeligneCech.frames F (map Z) E)

abbrev cycles := ((site t r A F E).order k).symm.trans (DeligneCech.direct F (map Z) (V:=DelignePairs.mark g) rfl k)
abbrev compare := (cycles t r A F E k).symm.dualMap

theorem agrees : (((site t r A F E).integrate k).trans (compare t r A F E k)).toLinearMap=
    DeligneCech.period F (map Z) (V:=DelignePairs.mark g) rfl E k := by
  apply LinearMap.ext;intro v
  apply LinearMap.ext;intro b
  let d := DeligneCech.direct F (map Z) (V:=DelignePairs.mark g) rfl k
  let c := (site t r A F E).order k
  change (diagram F (map Z)).pair (DeligneCech.frames F (map Z) E) k v (c.symm (c (d.symm b)))=_
  rw [LinearEquiv.symm_apply_apply]
  rfl

abbrev input : Input (diagram A p) (levels m) k x where
  site := site t r A F E
  V := RelativeBetti.Cohomology (DelignePairs.pair g) k
  L := RelativeBetti.lattice (DelignePairs.pair g) k
  M := DelignePairs.mixed g k
  cmp := compare t r A F E k
  w n := by rw [agrees];exact DeligneCechWeights.periods F E k n
  f b := by rw [agrees];exact DeligneIntrinsic.periods g F E k b

end SharpPeriods.DeligneFiberModels


end

/-! ## Instantiation on category-theoretic scheme fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiberModels
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase DeligneGeneric DeligneTerms
open AlgebraicBundleCech (diagram)
open DeligneCechWeights (levels)
open scoped AffineRings Schemes
variable {K:Type} [CommRing K] [Algebra ℂ K] {m:ℕ} {X Y Z W:Space} {p:X⟶affine K}
   {i:Y⟶X} {C:Cover X m} {g:W⟶Z} {D:Cover Z m}
   {x:K→ₐ[ℂ]ℂ}
open DeligneIntrinsic (map)
variable (p i x)
abbrev XAt := Schemes.fiber p (specMap x)
abbrev YAt := Schemes.fiber (i≫p) (specMap x)
abbrev mark := Schemes.fiberMap p (specMap x) i
def step : AlgebraicBundleSupportedPull.Step p i (map (XAt p x)) (mark p i x) (specMap x) :=
  ⟨inclusion p (specMap x),inclusion (i≫p) (specMap x),IsPullback.of_hasPullback _ _,by
    rw [PureActions.point_unique (mark p i x ≫ map (XAt p x)) (map (YAt p i x))]
    exact IsPullback.of_hasPullback _ _,fiberMap_fac p (specMap x) i⟩


attribute [local instance] DelignePairs.smooth DelignePairs.finite
variable [IsClosedImmersion i.left] [Pure (XAt p x)] [Pure (YAt p i x)]
abbrev rows (C:Cover X m) :=
  haveI := Schemes.locallyFinite (map (XAt p x))
  haveI := Schemes.separated (map (XAt p x))
  ((step p i x).cover C).regions (mark p i x)
abbrev reference (C:Cover X m) := PureFibers.layout (map (XAt p x)) (mark p i x) (rows p i x C)

abbrev fiber (R:Regions C i) (k:ℕ) : Input (diagram R p) (levels m) k x :=
  input ((step p i x).covered C) ((step p i x).cartesian C) R (rows p i x C) (reference p i x C) k

end SharpPeriods.DeligneFiberModels


end

/-! ## Agreement with the augmentation to the actual scheme-theoretic fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiberModels
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase DeligneGeneric DeligneTerms
open AlgebraicBundleCech (diagram)
open DeligneCechWeights (levels)
open scoped AffineRings Schemes
variable {K:Type} [CommRing K] [Algebra ℂ K] {m:ℕ} {X Y Z W:Space} {p:X⟶affine K}
   {i:Y⟶X} {C:Cover X m} {g:W⟶Z} {D:Cover Z m}
   {x:K→ₐ[ℂ]ℂ}
open DeligneIntrinsic (map)
open AlgebraicBundleCech
attribute [local instance] DelignePairs.smooth DelignePairs.finite
variable (p i x) [IsClosedImmersion i.left] [Pure (XAt p x)] [Pure (YAt p i x)]
   (R:Regions C i) (E:AffineRings.Layout (R.covering p).cochains) (k:ℕ)
abbrev terms := (coordinates R p E x).comp (fiber p i x R k).site.q.place
abbrev source (C:Cover X m) :=
  DeligneCech.atlas (rows p i x C) (map (XAt p x)) (V:=DelignePairs.mark (mark p i x)) rfl
abbrev target := (R.realization p E univ).fiber (mem_univ (atSlot (specMap x) E.base))

set_option maxHeartbeats 800000 in
theorem align : (source p i x C).Commutes (target p i x R E) (terms p i x R E k)
    (pairIso p (specMap x) i E.base).hom := by
  intro j
  apply ContinuousMap.ext
  intro a
  let F := rows p i x C
  let t := (step p i x).covered C
  let w : (F j).ring →ₐ[ℂ]ℂ := a
  let b := w.comp (t.ring R F j)
  let v := (target p i x R E).map j ((terms p i x R E k).map j a)
  have r : v.val = specMap b ≫ (R j).into := by
    change applyAt (R j).into _=_
    apply congrArg (applyAt (R j).into)
    apply (E.space j).injective
    exact (E.space j).store_point ((E.space j).store_mem (I:=⊥) (f:=b) bot_le)
  apply Subtype.ext
  change (specMap w ≫ (F j).into) ≫ inclusion p (specMap x)=v.val
  rw [r,show b=w.comp (t.ring R F j) from rfl,spec_comp,Category.assoc,Category.assoc,
     CoverMap.ring,spec_recover,CoverMap.lift_fac]
  rfl

end SharpPeriods.DeligneFiberModels


end

/-! ## The fiber filtrations use the ordinary scheme-local-system comparison -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiberModels
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase DeligneGeneric DeligneTerms
open AlgebraicBundleCech (diagram)
open DeligneCechWeights (levels)
open scoped AffineRings Schemes
variable {K:Type} [CommRing K] [Algebra ℂ K] {m:ℕ} {X Y Z W:Space} {p:X⟶affine K}
   {i:Y⟶X} {C:Cover X m} {g:W⟶Z} {D:Cover Z m}
   {x:K→ₐ[ℂ]ℂ}
open DeligneIntrinsic (map)
open AlgebraicBundleCech
attribute [local instance] DelignePairs.smooth DelignePairs.finite
variable (p i x) [IsClosedImmersion i.left] [Pure (XAt p x)] [Pure (YAt p i x)]
   (R:Regions C i) (E:AffineRings.Layout (R.covering p).cochains) (k:ℕ)
abbrev homology := cycles ((step p i x).covered C) ((step p i x).cartesian C) R (rows p i x C) (reference p i x C) k
set_option maxHeartbeats 800000 in
theorem homologous : linear R p E k x = homology p i x R k := by
  let J := (fiber p i x R k).site
  let s := source p i x C
  let t := target p i x R E
  let r := (pairIso p (specMap x) i E.base).symm
  apply LinearEquiv.ext
  intro b
  obtain ⟨c,rfl⟩ := (J.order k).surjective b
  have u := DeligneCech.natural k s t (terms p i x R E k) r (align p i x R E k) c
  change RelativeBetti.forward k r (augmentation t k ((coordinates R p E x).betti k (J.q.place.betti k c)))=
    (DeligneCech.resolves s k).linear ((J.order k).symm (J.order k c))
  rw [LinearEquiv.symm_apply_apply,DeligneCech.linear]
  exact (congrArg (fun a => RelativeBetti.forward k r (augmentation t k a))
    (DeligneCech.betti_comp k J.q.place (coordinates R p E x) c).symm).trans u

theorem equation : (fiber p i x R k).cmp=(linear R p E k x).symm.dualMap := by
  rw [homologous]

structure Claims : Prop where
  ordinary : ∀{K:Type} [CommRing K] [Algebra ℂ K] {m:ℕ} {X Y:Space}
    (p:X⟶affine K) (i:Y⟶X) {C:Cover X m} (x:K→ₐ[ℂ]ℂ) [IsClosedImmersion i.left]
    [Pure (XAt p x)] [Pure (YAt p i x)] (R:Regions C i) (E:AffineRings.Layout (R.covering p).cochains) (k:ℕ),
    (fiber p i x R k).cmp=(linear R p E k x).symm.dualMap ∧
    (fiber p i x R k).M=DelignePairs.mixed (mark p i x) k
theorem verified : Claims where
  ordinary := by
    intro K _ _ m X Y p i C x _ _ _ R E k
    exact ⟨equation p i x R E k,rfl⟩

end SharpPeriods.DeligneFiberModels
