module

public import PeriodDeligneBirational

@[expose] public section

/-! # Sections of finite affine morphisms determined on dense sets of complex points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiniteSection
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

variable {X Y Z:Space}

def Single (f:Y⟶X) (U:Set X.left) := ∀x:Point X,origin x∈U → ∃!y,along f y=x
def Section (f:Y⟶X) := ∃s:X⟶Y,s≫f=𝟙 _
variable [IsDomain K] [IsIntegrallyClosed K] {R:Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (g:K→ₐ[ℂ]R) (r:K)
theorem algebra (f:g.toRingHom.Finite) (b:r≠0) (u:Single (specMap g) (range (principal r).left)) :
    Section (specMap g) := by
  have lifts (x:Character K) (hx:x r≠0) : ∃!y:Character R,y.comp g=x := by
    obtain ⟨y,a,e⟩ := u (specMap x) ((principal_mem _ _).mpr hx)
    refine ⟨algebraMapOf y,spec_inj ?_,fun z h => spec_inj ?_⟩
    · rw [spec_comp,spec_recover];exact a
    rw [spec_recover]
    exact e _ ((spec_comp _ _).symm.trans (congrArg specMap h))
  have i : Injective g := (injective_iff_map_eq_zero g).mpr (by
    intro a h
    by_contra hn
    obtain ⟨x,e⟩ := DeligneQuasiFinite.witness _ (mul_ne_zero b hn)
    rw [map_mul] at e
    obtain ⟨y,hy,_⟩ := lifts x (left_ne_zero_of_mul e)
    rw [←hy,AlgHom.comp_apply,AlgHom.comp_apply,h,map_zero,mul_zero] at e
    exact e rfl)
  obtain ⟨q,hq⟩ := DeligneBirational.retraction g r i f b (fun x y e t => (lifts (x.comp g) t).unique rfl e.symm)
  refine ⟨specMap q,?_⟩
  rw [←spec_comp,hq]
  exact Over.OverMorphism.ext (Spec.map_id _)

end SharpPeriods.DeligneFiniteSection


end

/-! ## Preservation of the generic uniqueness hypothesis under base change -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiniteSection
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

variable {X Y Z:Space}

variable {p:Y⟶X} {U:Set X.left} (h:Single p U) (g:Z⟶X)
include h in
theorem Single.change : Single (pr₂ p g) (g.left ⁻¹' U) := by
  intro x hx
  obtain ⟨y,e,w⟩ := h (along g x) hx
  let z := join p g y x e
  refine ⟨z,join_snd ..,fun t ht => pull_ext _ _ ?_ (ht.trans (join_snd ..).symm)⟩
  exact (w _ ((square_apply p g t).trans (congrArg (along g) ht))).trans (join_fst ..).symm

include h in
theorem Single.comp (u:Z⟶Y) [IsIso u] : Single (u≫p) U := by
  intro x hx
  obtain ⟨y,e,w⟩ := h x hx
  refine ⟨y≫inv u,?_,fun z hz => ?_⟩
  · change (y≫inv u)≫u≫p=x
    rw [Category.assoc,IsIso.inv_hom_id_assoc];exact e
  rw [←w (z≫u) ((Category.assoc ..).trans hz),Category.assoc,IsIso.hom_inv_id,Category.comp_id]
include h in
theorem Single.mono {V:Set X.left} (s:V⊆U) : Single p V := fun _ hx => h _ (s hx)

variable [IsDomain K] [IsIntegrallyClosed K] (f:Y⟶affine K) [IsFinite f.left]
    (V:Set (affine K).left) (v:IsOpen V) (r:V.Nonempty) (s:Single f V)
include v r s in
theorem localAffine : Section f := by
  have : IsAffine Y.left := isAffine_of_isAffineHom f.left
  have : LocallyOfFiniteType Y.hom := by rw [←f.w];infer_instance
  let C := Chart.fromOpen (X:=Y) ⊤ (isAffineOpen_top Y.left)
  have : IsIso C.enter.left := (isIso_iff_isOpenImmersion_and_surjective _).mpr
    ⟨inferInstance,⟨range_eq_univ.mp (Chart.support_open_eq ⊤ (isAffineOpen_top Y.left))⟩⟩
  let H : affine C.ring ≅ Y := Over.isoMk (asIso C.enter.left) C.enter.w
  have : IsIso C.enter := inferInstanceAs (IsIso H.hom)

  let g := algebraMapOf (C.enter≫f)
  have e : specMap g=C.enter≫f := spec_recover _
  have a : IsFinite (specMap g).left := by rw [e,Over.comp_left];infer_instance
  obtain ⟨x,hx⟩ := r
  obtain ⟨_,⟨b,rfl⟩,hb,t⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx v
  have hn:b≠0 := fun z => hb (z ▸ x.asIdeal.zero_mem)
  have q : Single (specMap g) (range (principal b).left) := by
    rw [e,principal_range];exact (s.comp C.enter).mono t
  obtain ⟨w,hw⟩ := algebra g b ((IsFinite.SpecMap_iff _).mp a) hn q
  exact ⟨w≫C.enter,by rw [Category.assoc,←e,hw]⟩

end SharpPeriods.DeligneFiniteSection


end

/-! ## Uniqueness of lifts to a separated scheme on reduced opens -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiniteSection
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

variable {X Y Z:Space}

open CategoryTheory.Limits
variable {p:Y⟶X} [IsSeparated p.left] {U:Set X.left} (v:IsOpen U) (r:Dense U) (s:Single p U)
variable [LocallyOfFiniteType Z.hom] [AlgebraicGeometry.IsReduced Z.left] {f g:Z⟶Y} (j:Z⟶X) [IsOpenImmersion j.left]
include v r s in
theorem unique (a:f≫p=j) (b:g≫p=j) : f=g := by
  have : JacobsonSpace Z.left := LocallyOfFiniteType.jacobsonSpace Z.hom
  have e (x:Point Z) (hx:origin x∈j.left ⁻¹' U) : x≫f=x≫g := by
    apply (s (along j x) hx).unique
    · unfold along;rw [Category.assoc,a]
    unfold along;rw [Category.assoc,b]
  have : IsDominant (equalizer.ι f.left g.left) := by
    refine ⟨dense_iff_inter_open.mpr fun W hW w => ?_⟩
    obtain ⟨_,⟨x,hx,rfl⟩,hy⟩ := r.inter_open_nonempty _ (j.left.isOpenEmbedding.isOpenMap _ hW) (w.image _)
    have u : (W ∩ j.left ⁻¹' U).Nonempty := ⟨x,hx,hy⟩
    obtain ⟨y,⟨m,n⟩,z⟩ := nonempty_inter_closedPoints u (hW.inter (v.preimage j.left.continuous)).isLocallyClosed
    obtain ⟨t,ht⟩ := (Schemes.closedPoints Z).surjective ⟨y,z⟩
    have w : origin t=y := congrArg Subtype.val ht
    have c : t.left≫f.left=t.left≫g.left := congrArg Over.Hom.left (e t (w ▸ n))
    exact ⟨y,m,equalizer.lift t.left c (IsLocalRing.closedPoint ℂ),
      (congrArg (fun q => q (IsLocalRing.closedPoint ℂ)) (equalizer.lift_ι t.left c)).trans w⟩
  exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated p.left
    (congrArg Over.Hom.left (a.trans b.symm)) (equalizer.ι f.left g.left) (equalizer.condition ..))

end SharpPeriods.DeligneFiniteSection


end

/-! ## Local algebraic lifting on every affine chart of a smooth integral scheme -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiniteSection
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

variable {X Y Z:Space}

variable [Smooth X.hom] [AlgebraicGeometry.IsIntegral X.left] (C:Chart X)
  (p:Y⟶X) [IsFinite p.left] (U:Set X.left) (v:IsOpen U) (r:Dense U) (s:Single p U)
include v r s in
theorem chart : ∃z:affine C.ring⟶Y,z≫p=C.enter := by
  cases isEmpty_or_nonempty (affine C.ring).left
  · let u := (isInitialOfIsEmpty (X:=(affine C.ring).left)).to Y.left
    exact ⟨Over.homMk u (isInitialOfIsEmpty.hom_ext _ _),Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)⟩
  have : Smooth (affine C.ring).hom := by rw [←C.enter.w];infer_instance
  have : Algebra.Smooth ℂ C.ring := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P:=@Smooth) (φ:=CommRingCat.ofHom (algebraMap ℂ C.ring))).mp this)
  have : AlgebraicGeometry.IsIntegral (affine C.ring).left := isIntegral_of_isOpenImmersion C.enter.left
  have : IsDomain C.ring := (affine_isIntegral_iff C.ring).mp this
  have := DeligneNormalAlgebra.smooth C.ring
  have : IsFinite (pr₂ p C.enter).left := inferInstanceAs (IsFinite (Limits.pullback.snd p.left C.enter.left))
  have w : (C.enter.left ⁻¹' U).Nonempty := by
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := r.inter_open_nonempty _ C.support_open (range_nonempty _)
    exact ⟨x,hx⟩
  obtain ⟨f,e⟩ := localAffine (pr₂ p C.enter) (C.enter.left ⁻¹' U) (v.preimage C.enter.left.continuous) w (s.change C.enter)
  exact ⟨f≫pr₁ p C.enter,by rw [Category.assoc,square,←Category.assoc,e,Category.id_comp]⟩

end SharpPeriods.DeligneFiniteSection


end

/-! ## Gluing the unique global algebraic section -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFiniteSection
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

variable {X Y Z:Space}

open CategoryTheory.Limits
variable [Smooth X.hom] [AlgebraicGeometry.IsIntegral X.left]
  (p:Y⟶X) [IsFinite p.left] (U:Set X.left) (v:IsOpen U) (r:Dense U) (s:Single p U)
include v r s
theorem agrees {W:Scheme} (j:W⟶X.left) [IsOpenImmersion j] (f g:W⟶Y.left) (a:f≫p.left=j) (b:g≫p.left=j) : f=g := by
  let Z : Space := Over.mk (j≫X.hom)
  have : LocallyOfFiniteType Z.hom := inferInstanceAs (LocallyOfFiniteType (j≫X.hom))
  have : AlgebraicGeometry.IsReduced Z.left := isReduced_of_isOpenImmersion j
  let h : Z⟶X := Over.homMk j rfl
  have : IsOpenImmersion h.left := inferInstanceAs (IsOpenImmersion j)
  let f' : Z⟶Y := Over.homMk f (by rw [← p.w,←Category.assoc,a];rfl)
  let g' : Z⟶Y := Over.homMk g (by rw [← p.w,←Category.assoc,b];rfl)
  exact congrArg Over.Hom.left (unique v r s (f:=f') (g:=g') h (Over.OverMorphism.ext a) (Over.OverMorphism.ext b))
theorem global : ∃!z:X⟶Y,z≫p=𝟙 _ := by
  let C := X.left.affineCover
  let T (j:C.I₀) := @Chart.ofSpec X (X.left.affineOpenCover.X j) (C.f j) (C.map_prop j)
  choose a h using fun i => chart (T i) p U v r s
  let f (i:C.I₀) : C.X i⟶Y.left := (a i).left
  have b (i:C.I₀) : f i≫p.left=C.f i := congrArg Over.Hom.left (h i)
  have e (i j:C.I₀) : pullback.fst (C.f i) (C.f j)≫f i=pullback.snd (C.f i) (C.f j)≫f j := by
    apply agrees p U v r s (pullback.fst (C.f i) (C.f j)≫C.f i)
    · rw [Category.assoc,b]
    rw [Category.assoc,b,pullback.condition]
  let z := C.glueMorphisms f e
  have t : z≫p.left=𝟙 _ := by
    apply C.hom_ext
    intro i
    rw [←Category.assoc,show C.f i≫z=f i from C.ι_glueMorphisms f e i,b,Category.comp_id]
  let w : X⟶Y := Over.homMk z (by rw [←p.w,←Category.assoc,t,Category.id_comp])
  have q : w≫p=𝟙 _ := Over.OverMorphism.ext t
  exact ⟨w,q,fun a u => unique v r s (𝟙 X) u q⟩
omit v r s
def Claims := ∀{X Y:Space} [Smooth X.hom] [AlgebraicGeometry.IsIntegral X.left]
  (p:Y⟶X) [IsFinite p.left] (U:Set X.left),IsOpen U → Dense U → Single p U → ∃!z:X⟶Y,z≫p=𝟙 _
theorem verified : Claims := @global

end SharpPeriods.DeligneFiniteSection
