module

public import PeriodDeligneFiberModels
public import PeriodDeligneSpread
public import PeriodGeometricDirect.Diagrams
public import PeriodGeometricDirect.Strata

@[expose] public section

/-! # Bifiltered algebraic variation for a relative scheme pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFamilies
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase DeligneGeneric DeligneTerms
open DeligneFiberModels DeligneSpread Subcover
open AlgebraicBundleCech (diagram)
open DeligneCechWeights (levels)
open scoped AffineRings Schemes
variable {K:Type} [CommRing K] [Algebra ℂ K] {m:ℕ} {X Y:Space}
   (p:X⟶affine K) (i:Y⟶X) {C:Cover X m} (R:Regions C i) (k:ℕ)
variable [IsClosedImmersion i.left]
class PureAt : Prop where
  [ambient : ∀x,Pure (XAt p x)]
  [marked : ∀x,Pure (YAt p i x)]
attribute [instance] PureAt.ambient PureAt.marked

variable [PureAt p i]
abbrev data (x:K→ₐ[ℂ]ℂ) : Input (diagram R p) (levels m) k x := DeligneFiberModels.fiber p i x R k
abbrev Model (a:K) := DeligneSpread.Model (data p i R k) (put ℂ a)
def Generic := ∃a:K,a≠0 ∧ ∀b:K,b≠0 → a∣b → Algebra.IsStandardSmooth ℂ (Loc b) ∧ Model p i R k b

variable [Smooth X.hom] [Smooth Y.hom]
omit [PureAt p i] in
theorem smooth (j:Cech.Index m) : Algebra.Smooth ℂ ((diagram R p).R j) := by
  let q := PureAtlas.structureMap X
  have : Smooth q.left := inferInstanceAs (Smooth X.hom)
  have : Smooth (i≫q).left := by
    rw [PureActions.point_unique (i≫q) (PureAtlas.structureMap Y)]
    exact inferInstanceAs (Smooth Y.hom)
  exact PureCech.complex_smooth R q j

theorem generic [IsDomain K] [Algebra.FiniteType ℂ K] : Generic p i R k :=
  haveI : ∀j,Algebra.Smooth ℂ ((diagram R p).R j) := smooth p i R
  DeligneSpread.dense (data p i R k)

end SharpPeriods.DeligneFamilies


end

/-! ## Simultaneous refinement for all cohomological degrees through a bound -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFamilies
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase DeligneGeneric DeligneTerms
open DeligneFiberModels DeligneSpread Subcover
open AlgebraicBundleCech (diagram)
open DeligneCechWeights (levels)
open scoped AffineRings Schemes
variable {K:Type} [CommRing K] [Algebra ℂ K] {m:ℕ} {X Y:Space}
   (p:X⟶affine K) (i:Y⟶X) {C:Cover X m} (R:Regions C i) (k:ℕ)
variable {G:Diagram.Shape} {S:Rings K G} {B:DeligneRelative.Levels G} {l:ℕ}
    (J:∀x,Input S B l x) [∀i,Algebra.Smooth K (S.R i)]
    {L:Type} [CommRing L] [Algebra ℂ L] [IsDomain L] [Algebra.FiniteType ℂ L] (g:K→ₐ[ℂ]L)
theorem extend : ∃a:L,a≠0 ∧ ∀b:L,b≠0 → a∣b → Algebra.IsStandardSmooth ℂ (Away b) ∧
    DeligneSpread.Model J ((localize b).comp g) := by
  let _ := Localization.action g
  have := Localization.tower g
  let T := tensor L S
  have : ∀i,Algebra.Smooth L (T.R i) := AlgebraicBundleBase.smooth L S
  obtain ⟨a,ha,h⟩ := SpecializationStrata.generic_smooth L
  let M := Loc a
  have : IsDomain M := IsLocalization.Away.isDomain M ha
  have : Algebra.IsStandardSmooth ℂ M := h
  have : ∀i,Algebra.Smooth M ((tensor M T).R i) := AlgebraicBundleBase.smooth M T
  obtain ⟨c,hc,u⟩ := after (up J L) a ha (framed (up (up J L) M))
  refine ⟨a*c,mul_ne_zero ha hc,fun b hb hm => ?_⟩
  have : IsDomain (Away b) := IsLocalization.Away.isDomain _ hb
  have v : Algebra.IsStandardSmooth ℂ (Away b) := by
    obtain ⟨y,rfl⟩ := (dvd_mul_right a c).trans hm
    exact SmoothProj.Pair.Good.product h y
  exact ⟨v,down J (incl L S) (up J L) (cartesian L S) (initial J) (u (Away b) b hm)⟩

variable [IsClosedImmersion i.left] [Smooth p.left] [Smooth (i≫p).left] [PureAt p i]
theorem simultaneous : ∃a:L,a≠0 ∧ ∀b:L,b≠0 → a∣b → Algebra.IsStandardSmooth ℂ (Away b) ∧
    ∀n≤k,DeligneSpread.Model (data p i R n) ((localize b).comp g) := by
  have : ∀j,Algebra.Smooth K ((diagram R p).R j) := AlgebraicBundleSmooth.region p i R
  choose c hc he using fun n:Fin (k+1) => extend (data p i R n.val) g
  refine ⟨∏n,c n,Finset.prod_ne_zero_iff.mpr (fun n _ => hc n),fun b hb hm => ?_⟩
  have u (n:Fin (k+1)) := he n b hb ((Finset.dvd_prod_of_mem c (Finset.mem_univ n)).trans hm)
  exact ⟨(u 0).1,fun n h => (u ⟨n,by omega⟩).2⟩

end SharpPeriods.DeligneFamilies


end

/-! ## A finite smooth stratification of a pure-fibered scheme pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFamilies
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase DeligneGeneric DeligneTerms
open DeligneFiberModels DeligneSpread Subcover
open AlgebraicBundleCech (diagram)
open DeligneCechWeights (levels)
open scoped AffineRings Schemes
variable {K:Type} [CommRing K] [Algebra ℂ K] {m:ℕ} {X Y:Space}
   (p:X⟶affine K) (i:Y⟶X) {C:Cover X m} (R:Regions C i) (k:ℕ)
open RelativeBetti.Geometric
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable [IsClosedImmersion i.left] [PureAt p i]
def Models (T:Piece (affine K)) : Prop :=
  ∃(A:GeometricStrata.Site (affine K)) (hs:Smooth A.space.hom),
    Algebra.IsStandardSmooth ℂ A.R ∧ @GeometricStrata.Site.piece _ A hs=T ∧
      ∀n≤k,DeligneSpread.Model (data p i R n) (algebraMapOf A.enter)

variable [Smooth p.left] [Smooth (i≫p).left] [Algebra.FiniteType ℂ K]
include p in
theorem locally : LocallyOfFiniteType X.hom := by
  rw [←p.w];infer_instance

omit [Algebra.FiniteType ℂ K] in
theorem sites : GeometricStrata.Generic (Models p i R k) (Supports p i) := by
  apply GeometricStrata.generic
  intro A _
  obtain ⟨a,ha,h⟩ := simultaneous p i R k (algebraMapOf A.enter)
  let B := A.shrink a ha
  obtain ⟨hs,ht⟩ := h a ha dvd_rfl
  have : Algebra.IsStandardSmooth ℂ B.R := hs
  have he : Smooth B.space.hom := GeometricDirect.affine_smooth
  have e : algebraMapOf (principal a ≫ A.enter) = (localize a).comp (algebraMapOf A.enter) := by
    apply spec_inj
    rw [spec_comp,spec_recover,spec_recover];rfl
  rw [←e] at ht
  exact ⟨a,ha,he,B,he,hs,rfl,ht⟩

variable [CompactSpace X.left]
theorem partition : ∃D:Partition (affine K) univ,∀T∈D.pieces,Models p i R k T ∧ Supports p i T.support := by
  have := locally p
  exact (sites p i R k).all (selectable p i)

end SharpPeriods.DeligneFamilies


end

/-! ## The dense-open and stratified statements -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFamilies
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase DeligneGeneric DeligneTerms
open DeligneFiberModels DeligneSpread Subcover
open AlgebraicBundleCech (diagram)
open DeligneCechWeights (levels)
open scoped AffineRings Schemes
variable {K:Type} [CommRing K] [Algebra ℂ K] {m:ℕ} {X Y:Space}
   (p:X⟶affine K) (i:Y⟶X) {C:Cover X m} (R:Regions C i) (k:ℕ)
open RelativeBetti.Geometric
structure Claims : Prop where
  generic : ∀{K:Type} [CommRing K] [Algebra ℂ K] {m:ℕ} {X Y:Space}
    (p:X⟶affine K) (i:Y⟶X) {C:Cover X m} (R:Regions C i) (k:ℕ)
    [IsClosedImmersion i.left] [PureAt p i] [Smooth X.hom] [Smooth Y.hom]
    [IsDomain K] [Algebra.FiniteType ℂ K],Generic p i R k
  partition : ∀{K:Type} [CommRing K] [Algebra ℂ K] {m:ℕ} {X Y:Space}
    (p:X⟶affine K) (i:Y⟶X) {C:Cover X m} (R:Regions C i) (k:ℕ)
    [IsClosedImmersion i.left] [PureAt p i] [Smooth p.left] [Smooth (i≫p).left]
    [Algebra.FiniteType ℂ K] [CompactSpace X.left],
    ∃D:Partition (affine K) univ,∀T∈D.pieces,Models p i R k T ∧ Supports p i T.support
theorem verified : Claims := ⟨@generic,@partition⟩

end SharpPeriods.DeligneFamilies
