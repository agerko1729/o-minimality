module

public import PeriodAlgebraicBundleSmooth.Chart

@[expose] public section

/-! # Smoothness of affine intersection schemes over the base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSmooth
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleCech
open AlgebraicBundleOrigin AlgebraicBundleCoherent AlgebraicBundleFaithful AlgebraicBundleBase
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundle GeometricDiagram

open Schemes
variable {X Y Z : Schemes.Space}
theorem opened {W : X.left.Opens} (v : Y ⟶ X) [Mono v.left] (h : range v.left ⊆ W)
    (u : ∀T:Schemes.Space,∀g:T⟶X,range g.left ⊆ W → ∃j,j ≫ v = g) : IsOpenImmersion v.left := by
  let T := Over.mk (W.ι ≫ X.hom)
  let f : T ⟶ X := Over.homMk W.ι rfl
  obtain ⟨j,hj⟩ := u T f W.range_ι.subset
  have he : j.left ≫ v.left = W.ι := congrArg Over.Hom.left hj
  let l := IsOpenImmersion.lift W.ι v.left (h.trans W.range_ι.superset)
  have hl : l ≫ W.ι = v.left := IsOpenImmersion.lift_fac ..
  let e : Y.left ≅ (W : Scheme) :=
    { hom := l
      inv := j.left
      hom_inv_id := (cancel_mono v.left).mp (by rw [Category.assoc,he,hl,Category.id_comp])
      inv_hom_id := (cancel_mono W.ι).mp (by rw [Category.assoc,hl,he,Category.id_comp]) }
  have : IsIso l := ⟨e.inv,e.hom_inv_id,e.inv_hom_id⟩
  have : IsOpenImmersion l := inferInstance
  rw [← hl]
  infer_instance

theorem smooth_region (p : X ⟶ Z) (i : Y ⟶ X) [Mono i.left] [Smooth p.left] [Smooth (i ≫ p).left]
    {W : X.left.Opens} {r : Prop} (A : Region i W r) : Smooth (A.into ≫ p).left := by
  by_cases h : r
  · obtain ⟨v,hv⟩ := A.factors h
    have he : v.left ≫ i.left = A.into.left := congrArg Over.Hom.left hv
    have : Mono v.left := mono_of_mono_fac he
    have : IsOpenImmersion v.left := opened (W := i.left ⁻¹ᵁ W) v (by
      rintro _ ⟨x,rfl⟩
      change (v.left ≫ i.left) x ∈ W
      rw [he];exact A.inside (mem_range_self x)) (by
        intro T g hg
        obtain ⟨j,hj⟩ := A.universal T (g ≫ i) (by rintro _ ⟨x,rfl⟩;exact hg (mem_range_self x)) (fun _ => ⟨g,rfl⟩)
        refine ⟨j,Over.OverMorphism.ext ?_⟩
        apply (cancel_mono i.left).mp
        change (j.left ≫ v.left) ≫ i.left = _
        rw [Category.assoc,he];exact congrArg Over.Hom.left hj)
    rw [← hv,Category.assoc]
    exact inferInstanceAs (Smooth (v.left ≫ (i ≫ p).left))
  have : IsOpenImmersion A.into.left := opened A.into A.inside fun T g hg =>
    A.universal T g hg fun a => (h a).elim
  exact inferInstanceAs (Smooth (A.into.left ≫ p.left))

theorem region {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K) (i : Y ⟶ X)
    [Mono i.left] [Smooth p.left] [Smooth (i ≫ p).left] {m} {C : Cover X m} (A : Regions C i)
    (j : Cech.Index m) : Algebra.Smooth K ((A.covering p).ring j) := by
  let f := (A j).into ≫ p
  have h : Smooth (specMap (algebraMapOf f)).left := by rw [spec_recover];exact smooth_region p i (A j)
  exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)
    (φ := CommRingCat.ofHom (algebraMapOf f).toRingHom)).mp h)

variable {p : X ⟶ Z} {i : Y ⟶ X} [Smooth p.left] [Smooth (i ≫ p).left] [IsClosedImmersion i.left]
    {U : LocalPeriods.Patch Z} (A : LocalPeriods.Atlas p i U)

theorem smooth : ∀j,Algebra.Smooth U.ring ((terms A).R j) := by
  have : Smooth (U.projection p).left := inferInstanceAs (Smooth (Limits.pullback.snd p.left U.enter.left))
  have : Smooth (U.mark p i ≫ U.projection p).left := by
    rw [pullMap_snd]
    exact inferInstanceAs (Smooth (Limits.pullback.snd (i ≫ p).left U.enter.left))
  exact region (U.projection p) (U.mark p i) A.regions
end SharpPeriods.AlgebraicBundleSmooth


end

/-! ## Intrinsic de Rham cohomology of relatively smooth algebraic pairs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSmooth
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleCech
open AlgebraicBundleOrigin AlgebraicBundleCoherent AlgebraicBundleFaithful AlgebraicBundleBase
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundle GeometricDiagram
open AlgebraicBundleClasses
variable {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    (D : GeometricPeriods.Image P) (C : AlgebraicBundle.Chart D.M)
open LocalPeriods
variable [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [Nontrivial C.ring]
    (A : Atlas P.p P.i (AlgebraicBundleClasses.test D C)) (hD : RegularSingular D.F)
theorem smooth_terms : ∀i,Algebra.Smooth C.ring ((terms A).R i) := smooth A
attribute [local instance] smooth_terms
abbrev modules (k : ℕ) : Module C.ring ((terms A).H k) := baseModule (terms A) k
attribute [local instance] modules
abbrev data := A.regions.covering ((AlgebraicBundleClasses.test D C).projection P.p)
def first (k : ℕ) : A.Classes k ≃ₗ[C.ring] (terms A).H k := by
  have h : ∀i,Algebra.Smooth C.ring ((data D C A).ring i) := smooth A
  have : ∀i,Algebra.FormallySmooth C.ring ((data D C A).ring i) := fun i => (h i).1
  exact AlgebraicBundleOrdinary.comparison (data D C A) (plain _ _) (Embeddings.generators _) k
theorem first_class {k} (w : A.Classes k) : first D C A k w=class_ A w := rfl
def sections : A.Classes P.degree ≃ₗ[C.ring] C.sections :=
  (first D C A _).trans (chart D C (terms A) (layout A) (patch A) hD (paths A (stable P)))
theorem period (w : A.Classes P.degree) : Computes D C A w (sections D C A hD w) := by
  intro x b
  obtain ⟨a,rfl⟩ := ((source D C A).homology x).surjective b
  exact (agrees D C (terms A) (layout A) (patch A) hD (paths A (stable P)) (class_ A w) x a).trans
    (AlgebraicBundleCech.value A w x a).symm
omit [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] in
theorem separates (w : A.Classes P.degree) {u v : C.sections}
    (hu : Computes D C A w u) (hv : Computes D C A w v) : u=v := by
  apply RationalMorphism.separates
  intro x hx b
  obtain ⟨y,rfl⟩ := onto D C hx
  obtain ⟨a,rfl⟩ := (D.dual _).surjective b
  rw [D.eval,D.eval,hu y a,hv y a]
include hD in
theorem faithful (v w : A.Classes P.degree)
    (h : ∀x : Pt C.ring,A.value v (Schemes.specMap x)=A.value w (Schemes.specMap x)) : v=w := by
  apply (sections D C A hD).injective
  exact separates D C A v (period D C A hD v) (fun x a => (period D C A hD w x a).trans
    (DFunLike.congr_fun (h x).symm a))
include hD in
theorem unique (u : C.sections) : ∃! w, Computes D C A w u := by
  obtain ⟨w,rfl⟩ := (sections D C A hD).surjective u
  refine ⟨w,period D C A hD w,fun v hv => (sections D C A hD).injective ?_⟩
  exact separates D C A v (period D C A hD v) hv
end SharpPeriods.AlgebraicBundleSmooth


end

/-! ## Comparison for arbitrary smooth pairs and diagrams on a whole chart -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSmooth
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleCech
open AlgebraicBundleOrigin AlgebraicBundleCoherent AlgebraicBundleFaithful AlgebraicBundleBase
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundle GeometricDiagram
open AlgebraicBundleClasses
variable {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    (D : GeometricPeriods.Image P) (C : AlgebraicBundle.Chart D.M)
attribute [local instance] baseModule
structure Claims : Prop where
  diagram : ∀ {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    (D : GeometricPeriods.Image P) (C : AlgebraicBundle.Chart D.M) {G : Diagram.Shape}
    (S : Rings C.ring G) (E : S.Presentation) (L : ∀j,Link S j P.p P.i (base D C) univ)
    [∀i,Algebra.Smooth C.ring (S.R i)], RegularSingular D.F → AlgebraicBundleApproach.Surjects S →
    ∃! e : S.H P.degree ≃ₗ[C.ring] C.sections,
      (∀w,Agrees D C S E (L P.degree) w (e w)) ∧
      ∀ i w,(D.F.affine C.U).apply ((coordinates D C).component i) (e w) =
        e (rate S (coordinates D C) P.degree i w)
  pair : ∀ {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    (D : GeometricPeriods.Image P) (C : AlgebraicBundle.Chart D.M)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [Nontrivial C.ring]
    (A : LocalPeriods.Atlas P.p P.i (AlgebraicBundleClasses.test D C)), RegularSingular D.F →
    ∃! e : A.Classes P.degree ≃ₗ[C.ring] C.sections,∀w,Computes D C A w (e w)
theorem verified : Claims where
  diagram D C _ S E L _ h u := by
    refine ⟨chart D C S E L h u,⟨agrees D C S E L h u,fun i w => derivative D C S E L h u w i⟩,fun f hf => ?_⟩
    apply LinearEquiv.ext
    exact fun w => (entire D C S E _ h u w).unique (hf.1 w) (agrees D C S E L h u w)
  pair D C _ _ _ A h := ⟨sections D C A h, period D C A h,
    fun _ he => LinearEquiv.ext fun w => separates D C A w (he w) (period D C A h w)⟩
end SharpPeriods.AlgebraicBundleSmooth
