module

public import PeriodAlgebraicBundleOrigin.Regular

@[expose] public section

/-! # Relative classes have regular coordinates on a dense open -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleOrigin
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport
open AlgebraicBundle AlgebraicBundleApproach ArithmeticPullback
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M) (F : Connection M)
    {K : Type} [CommRing K] [Algebra ℂ K] (q : C.ring →ₐ[ℂ] K) {G : Diagram.Shape}
    (S : Rings K G) (k : ℕ) (U : Set (Pt K))
namespace Bond
open Subcover
variable {C F q S k U} [Algebra.Smooth ℂ K] (H : Bond C F q S k U)
    (E : S.Presentation) (w : S.H k)

theorem pull_value {B : Type} [CommRing B] [Algebra ℂ B] [Algebra.Smooth ℂ B]
    {T : Rings B G} {a : K →ₐ[ℂ] B} {u : AlgebraicBundleBase.Morphism a S T}
    (h : u.Cartesian) {V : Set (Pt B)} (hv : MapsTo (pre a) V U) (D : T.Presentation)
    (z : Pt B) (i : Fin C.r) :
    coefficients T D (H.pull h hv).row (u.coho k w) z i = coefficients S E H.row w (pre a z) i := by
  unfold AlgebraicBundleApproach.coefficients
  rw [AlgebraicBundlePeriod.natural S E D u]
  apply congrArg
  apply (H.row _).injective
  rw [← row_pull H h hv,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

variable (H : Bond C F q S k univ) {E w} (Z : Origin S E w)
theorem origin_value (x : Pt K) (hx : x Z.b≠0) (i : Fin C.r) :
    coefficients Z.T Z.F (origin Z H).row Z.u x i = coefficients S E H.row w x i := by
  unfold AlgebraicBundleApproach.coefficients
  rw [Z.pairs x hx]
  apply congrArg
  apply (H.row _).injective
  rw [← row_origin Z H,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] [IsDomain K]
include Z in
theorem generic (hF : RegularSingular F) :
    ∃ d : K,d≠0 ∧ ∃ a : Fin C.r → Loc d,
      ∀ (z : Pt (Loc d)) i,coefficients S E H.row w (pre (put ℂ d) z) i = z (a i) := by
  obtain ⟨c,hc,h⟩ := AlgebraicBundleRealization.dense Z.T k
  let d := c * Z.b
  have hd : d ≠ 0 := mul_ne_zero hc Z.ne
  obtain ⟨hs,T,u,hs',hu,⟨A⟩⟩ := h d (dvd_mul_right c _)
  have : IsDomain (Loc d) := IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have : Algebra.IsStandardSmooth ℂ (Loc d) := hs
  have : ∀i, Algebra.Smooth (Loc d) (T.R i) := hs'
  have : ∀i,Algebra.Smooth ℂ (T.R i) := fun i => Algebra.Smooth.comp ℂ (Loc d) _
  let D : T.Presentation := fun i => AffineRings.affine (T.R i)
  have hb : MapsTo (pre (put ℂ d)) univ {x | x Z.b≠0} :=
    fun z _ => ((IsLocalization.Away.isUnit_of_dvd d (dvd_mul_left Z.b c)).map z).ne_zero
  let J := (origin Z H).pull hu hb
  obtain ⟨a,ha⟩ := J.realize A hF D (u.coho k Z.u)
  refine ⟨d,hd,a,fun z i => ?_⟩
  rw [← H.origin_value Z _ (hb (mem_univ z)),← pull_value (origin Z H) Z.F Z.u hu hb D z i]
  exact (criterion _ _ _ _ _).mp ha z i

end Bond
end SharpPeriods.AlgebraicBundleOrigin


end

/-! ## Integral principal opens inside every nonempty open -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleOrigin
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport
open AlgebraicBundle AlgebraicBundleApproach ArithmeticPullback
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M) (F : Connection M)
    {K : Type} [CommRing K] [Algebra ℂ K] (q : C.ring →ₐ[ℂ] K) {G : Diagram.Shape}
    (S : Rings K G) (k : ℕ) (U : Set (Pt K))
open Schemes

theorem irreducible {B : Type} [CommRing B] [IsDomain B] :
    IsIrreducible (univ : Set (PrimeSpectrum B)) := by
  apply PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mpr
  rw [PrimeSpectrum.vanishingIdeal_univ,nilradical_eq_zero]
  exact inferInstanceAs (⊥ : Ideal B).IsPrime

theorem principal_domain [Algebra.Smooth ℂ K] {m : ℕ} (D : Coframe.Coordinates ℂ K (Fin m))
    {a : K} (ha : a ≠ 0) : ∃ b : K, IsDomain (Away b) ∧ localize b a ≠ 0 := by
  have co := AffineArithmetic.coordinates D
  have : _root_.IsReduced K := RationalSections.reduced (SpecializationModules.etale co)
  obtain ⟨x,hx⟩ : ∃ x : Pt K, x a ≠ 0 := by
    by_contra! h
    exact ha (RationalSections.coordinate_ext co (fun t => (h t).trans (map_zero t).symm))
  obtain ⟨C,hc,hC⟩ := GeometricComparison.open_chart (FreeConnection.sheaf K 1)
    (IsOpenImmersion.isOpen_range (principal a).left) ⟨_,(principal_mem a x).mpr hx⟩
  have := hc
  let j := (Op.chart C.U).enter
  have hj : range j.left ⊆ range (principal a).left := C.U.property.range_fromSpec.subset.trans hC
  let y : (Schemes.affine C.ring).left := (⟨⊥,inferInstance⟩ : PrimeSpectrum C.ring)
  have hy : j.left y ∈ range j.left := mem_range_self _
  obtain ⟨_,⟨b,rfl⟩,hb,hi⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens (R := K)).exists_subset_of_mem_open
    hy (IsOpenImmersion.isOpen_range j.left)
  have hi' : range (principal b).left ⊆ range j.left := (principal_range b).subset.trans hi
  have hz : j.left y ∈ range (principal b).left := (principal_range b).superset hb
  have hg : IsIrreducible (range j.left) := by
    rw [← image_univ]
    exact (irreducible (B := C.ring)).image j.left j.left.continuous.continuousOn
  have e := hg.preimage (principal b).left.isOpenEmbedding ⟨_,hy,hz⟩
  rw [show (principal b).left ⁻¹' range j.left = univ from eq_univ_of_forall fun z => hi' (mem_range_self z)] at e
  have he := PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp
    (show IsIrreducible (univ : Set (PrimeSpectrum (Away b))) from e)
  rw [PrimeSpectrum.vanishingIdeal_univ,nilradical_eq_zero] at he
  have : NoZeroDivisors (Away b) := ⟨fun h => he.mem_or_mem h⟩
  obtain ⟨z,heq⟩ := hz
  have nz := (principal_range a).subset (hj (heq.symm ▸ hy))
  change localize b a ∉ (show PrimeSpectrum (Away b) from z).asIdeal at nz
  have hn : localize b a ≠ 0 := fun h => nz (by rw [h]; exact Ideal.zero_mem _)
  have : Nontrivial (Away b) := ⟨⟨_,_,hn⟩⟩
  exact ⟨b,NoZeroDivisors.to_isDomain _,hn⟩
end SharpPeriods.AlgebraicBundleOrigin


end

/-! ## Clearing a second localization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleOrigin
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport
open AlgebraicBundle AlgebraicBundleApproach ArithmeticPullback
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M) (F : Connection M)
    {K : Type} [CommRing K] [Algebra ℂ K] (q : C.ring →ₐ[ℂ] K) {G : Diagram.Shape}
    (S : Rings K G) (k : ℕ) (U : Set (Pt K))
open Schemes AlgebraicBundleExtension

theorem clear {f : Pt K → ℂ} {a b : K} [IsDomain (Away b)] (ha : localize b a ≠ 0)
    {d : Away b} (hd : d ≠ 0) (h : d∈denominators (f ∘ pre (localize b))) :
    ∃ t∈denominators f, a*t ≠ 0 := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨j,u,hu⟩ := IsLocalization.Away.surj b d
  obtain ⟨l,w,hw⟩ := IsLocalization.Away.surj b v
  change d * localize b b ^ j = localize b u at hu
  change v * localize b b ^ l = localize b w at hw
  refine ⟨u*b^(l+1),⟨w*b^(j+1),fun x => ?_⟩,?_⟩
  · by_cases he : x b = 0
    · simp [he]
    let y := Schemes.extend b ⟨x,he⟩
    have eq : y.comp (localize b) = x := extend_comp _ _
    have ev (r) : y (localize b r) = x r := AlgHom.congr_fun eq r
    have h₁ := congrArg y hu
    have h₂ := congrArg y hw
    simp only [map_mul,map_pow,ev] at h₁ h₂
    have h₃ := hv y
    change y d * f (y.comp (localize b)) = y v at h₃
    rw [eq] at h₃
    simp only [map_mul,map_pow,← h₁,← h₂,← h₃,pow_succ]
    ring
  · intro he
    have e := congrArg (localize b) he
    rw [map_mul,map_mul,map_pow,map_zero,← hu] at e
    have hb : localize b b≠0 := (IsLocalization.Away.algebraMap_isUnit b).ne_zero
    exact mul_ne_zero ha (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hb)) (pow_ne_zero _ hb)) e
end SharpPeriods.AlgebraicBundleOrigin


end

/-! ## Sufficient hypotheses on the diagram or on its class -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleOrigin
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport
open AlgebraicBundle AlgebraicBundleApproach ArithmeticPullback
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M) (F : Connection M)
    {K : Type} [CommRing K] [Algebra ℂ K] (q : C.ring →ₐ[ℂ] K) {G : Diagram.Shape}
    (S : Rings K G) (k : ℕ) (U : Set (Pt K))
open AlgebraicBundleBase
open scoped TensorProduct

theorem finite (E : S.Presentation) (i) : Algebra.FiniteType ℂ (S.R i) :=
  Algebra.FiniteType.of_surjective (E i).π (E i).onto
theorem finite_tensor (L : Type) [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L] [Algebra K L]
    [IsScalarTower ℂ K L] (E : S.Presentation) (i) : Algebra.FiniteType ℂ ((tensor L S).R i) := by
  have := finite S E i
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℂ K (S.R i)
  have : Algebra.FiniteType L (L ⊗[K] S.R i) := inferInstance
  exact Algebra.FiniteType.trans (S := L) inferInstance this
def presentation (L : Type) [CommRing L] [Algebra ℂ L] [Algebra.FiniteType ℂ L] [Algebra K L]
    [IsScalarTower ℂ K L] (E : S.Presentation) : (tensor L S).Presentation := by
  have := finite_tensor S L E
  exact fun i => AffineRings.affine _

def Resolved (G : Diagram.Shape) :=
  ∀ (K : Type) [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] [IsDomain K]
    (S : Rings K G) [∀i,Algebra.FiniteType ℂ (S.R i)] (E : S.Presentation) (k : ℕ) (w : S.H k),
      Nonempty (Origin S E w)

variable [Algebra.Smooth ℂ K]
theorem smooth_away (b : K) : Algebra.Smooth ℂ (Schemes.Away b) := by
  have : Algebra.IsStandardSmooth K (Schemes.Away b) := Algebra.IsStandardSmooth.localization_away b
  exact Algebra.Smooth.comp ℂ K _
attribute [local instance] smooth_away

variable {k} (w : S.H k)
def Eligible :=
  ∀ (b : K) [IsDomain (Schemes.Away b)] (F : (tensor (Schemes.Away b) S).Presentation),
    Nonempty (Origin _ F ((incl (Schemes.Away b) S).coho k w))

theorem resolved (h : Resolved G) : Eligible S w := by
  intro b _ D
  have := finite _ D
  exact h _ _ D k _
theorem smooth_class [∀i,Algebra.Smooth K (S.R i)] : Eligible S w := by
  intro b _ D
  have := AlgebraicBundleBase.smooth (Schemes.Away b) S
  have : ∀i,Algebra.Smooth ℂ ((tensor (Schemes.Away b) S).R i) :=
    fun _ => Algebra.Smooth.comp ℂ (Schemes.Away b) _
  exact ⟨AlgebraicBundleOrigin.smooth _ D _⟩
end SharpPeriods.AlgebraicBundleOrigin


end

/-! ## Algebraization on the entire parameter chart -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleOrigin
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport
open AlgebraicBundle AlgebraicBundleApproach ArithmeticPullback
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M) (F : Connection M)
    {K : Type} [CommRing K] [Algebra ℂ K] (q : C.ring →ₐ[ℂ] K) {G : Diagram.Shape}
    (S : Rings K G) (k : ℕ) (U : Set (Pt K))
open AlgebraicBundleBase
open scoped TensorProduct
namespace Bond
variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] {C F q S k} [Algebra.Smooth ℂ K]
    (H : Bond C F q S k univ) (hF : RegularSingular F) {m : ℕ}
    (D : Coframe.Coordinates ℂ K (Fin m)) (E : S.Presentation) (w : S.H k) (he : Eligible S w)
include hF D he

theorem dense (i : Fin C.r) :
    AlgebraicBundleExtension.DenseRegular (fun x => coefficients S E H.row w x i) := by
  intro a ha
  obtain ⟨b,hb,hab⟩ := principal_domain D ha
  let L := Schemes.Away b
  have : IsDomain L := hb
  have : Algebra.Smooth ℂ L := smooth_away b
  let T := tensor L S
  let J := presentation S L E
  let u := incl L S
  obtain ⟨Z⟩ := he b J
  have hU : MapsTo (pre (Schemes.localize b)) univ univ := mapsTo_univ _ _
  let B := H.pull (cartesian L S) hU
  obtain ⟨d,hd,c,hc⟩ := B.generic Z hF
  let f := fun x => AlgebraicBundleApproach.coefficients S E H.row w x i
  obtain ⟨l,hl⟩ := AlgebraicBundleExtension.localized (f := f ∘ pre (Schemes.localize b)) d (c i) (fun z =>
    (H.pull_value E w (cartesian L S) hU J (pre (Subcover.put ℂ d) z) i).symm.trans (hc z i))
  exact clear hab (pow_ne_zero _ hd) hl

theorem extend (hs : Surjects S) :
    ∃! a,AlgebraicBundleApproach.Represents S E H.row w a :=
  AlgebraicBundleApproach.extend S E H.row w D H.behaves hs (H.dense hF D E w he)

end Bond

structure Claims : Prop where
  generic : ∀ {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    {C : Chart M} {F : Connection M} {K : Type} [CommRing K] [Algebra ℂ K]
    [Algebra.Smooth ℂ K] [IsDomain K] {q : C.ring →ₐ[ℂ] K} {G : Diagram.Shape}
    {S : Rings K G} {k : ℕ} {E : S.Presentation} {w : S.H k} (H : Bond C F q S k univ),
    Origin S E w → RegularSingular F → ∃ d : K,d≠0 ∧ ∃ a : Fin C.r → Subcover.Loc d,
      ∀ (z : Pt (Subcover.Loc d)) i,coefficients S E H.row w (pre (Subcover.put ℂ d) z) i = z (a i)
  entire : ∀ {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    {C : Chart M} {F : Connection M} {K : Type} [CommRing K] [Algebra ℂ K]
    [Algebra.Smooth ℂ K] {q : C.ring →ₐ[ℂ] K} {G : Diagram.Shape}
    {S : Rings K G} {k : ℕ} (H : Bond C F q S k univ),
    RegularSingular F → ∀ {m : ℕ} (_ : Coframe.Coordinates ℂ K (Fin m)) (E : S.Presentation) (w : S.H k),
    Eligible S w → Surjects S → ∃! a,AlgebraicBundleApproach.Represents S E H.row w a

theorem verified : Claims :=
  ⟨fun H Z h => H.generic Z h,fun H h _ D E w he hs => H.extend h D E w he hs⟩
end SharpPeriods.AlgebraicBundleOrigin
