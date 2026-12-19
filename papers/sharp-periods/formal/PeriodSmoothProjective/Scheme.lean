module

public import PeriodSmoothProjective.Cover
public import PeriodProj.Standard
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Localization.Ideal

@[expose] public section

/-!
# Smoothness and affine open covers of the original projective scheme
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj

open scoped BigOperators

open MvPolynomial

/-!
## Smoothness of the structure morphism of Proj implies smoothness of the chart algebras
-/

section Scheme

open CategoryTheory AlgebraicGeometry Koszul

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  (𝒜 : ℕ → Submodule K R) [GradedRing 𝒜]

def constants : K →+* 𝒜 0 where
  toFun x := ⟨algebraMap K R x,by rw [Algebra.algebraMap_eq_smul_one]; exact (𝒜 0).smul_mem _ SetLike.GradedOne.one_mem⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

def structureMap : AlgebraicGeometry.Proj 𝒜 ⟶ Spec (.of K) :=
  AlgebraicGeometry.Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (constants 𝒜))

theorem scalar_val (f : R) (x : K) :
    (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f) (constants 𝒜 x)).val =
      algebraMap K (Localization.Away f) x := by
  rw [IsScalarTower.algebraMap_apply K R (Localization.Away f)]
  rfl

variable {ι : Type} [LinearOrder ι] (p : ι → R) (h : Proj.Standard K p 𝒜) (i : ι)

def toAffine : Spec (.of (Ring K p i)) ⟶ AlgebraicGeometry.Proj 𝒜 :=
  Spec.map (CommRingCat.ofHom (Proj.equivalence K p 𝒜 h (basic i)).toRingHom) ≫
    AlgebraicGeometry.Proj.awayι 𝒜 _ (Proj.prod_degree K p 𝒜 h _) (Finset.card_pos.mpr (by simp [basic]))

theorem isIso_of_equiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    IsIso (CommRingCat.ofHom e.toRingHom) := e.toCommRingCatIso.isIso_hom

instance : IsOpenImmersion (toAffine 𝒜 p h i) := by
  have := isIso_of_equiv (Proj.equivalence K p 𝒜 h (basic i))
  unfold toAffine
  infer_instance

theorem toAffine_base :
    toAffine 𝒜 p h i ≫ structureMap 𝒜 = Spec.map (CommRingCat.ofHom (algebraMap K (Ring K p i))) := by
  simp only [toAffine,structureMap,Category.assoc,AlgebraicGeometry.Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp]
  congr 1

include h in
theorem scheme_smooth [AlgebraicGeometry.Smooth (structureMap 𝒜)] : ∀ j, Algebra.Smooth K (Ring K p j) := by
  intro j
  have hh : AlgebraicGeometry.Smooth (toAffine 𝒜 p h j ≫ structureMap 𝒜) := inferInstance
  rw [toAffine_base,HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)] at hh
  exact RingHom.smooth_algebraMap.mp hh

end Scheme

/-!
## The homogeneous opens cover the original projective scheme
-/

section Exhaustion

open Koszul Proj CategoryTheory AlgebraicGeometry

variable {ι K R : Type} [LinearOrder ι] [Field K] [CommRing R] [Algebra K R]
  (p : ι → R) (𝒜 : ℕ → Submodule K R) [GradedRing 𝒜]
  (h : ∀ i, p i ∈ 𝒜 1) (g : Function.Surjective (aeval p : MvPolynomial ι K →ₐ[K] R))

include h g in
omit [LinearOrder ι] in
theorem original_cover : ⨆ i, AlgebraicGeometry.Proj.basicOpen 𝒜 (p i) = ⊤ := by
  refine AlgebraicGeometry.Proj.iSup_basicOpen_eq_top' 𝒜 p (fun i => ⟨1,h i⟩) (top_unique ?_)
  intro x hx
  clear hx
  obtain ⟨q,rfl⟩ := g x
  let B := Algebra.adjoin (𝒜 0) (Set.range p)
  change aeval p q ∈ B
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]; exact B.algebraMap_mem (constants 𝒜 a)
  | add x y hx hy => rw [map_add]; exact B.add_mem hx hy
  | mul_X x j hx =>
    rw [map_mul,aeval_X]
    exact B.mul_mem hx (Algebra.subset_adjoin ⟨_,rfl⟩)

namespace Cover

variable [Fintype ι] {p} (C : Cover K p)

theorem radical (i : ι) : p i ∈ (Ideal.span (Set.range C.new)).radical := by
  let S := basic i
  let I := Ideal.span (Set.range C.new)
  let L := I.map (incl p S)
  have hf : Ideal.span (Set.range (fun t => value p i (C.formula t))) ≤
      L.comap (chart K p S).val := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨t,rfl⟩
    have hu := (unit p S (at_basic i)).pow (C.d+1)
    obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp hu
    have hh : incl p S (aeval p (C.formula t)) ∈ L :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨t,rfl⟩)
    have hm := L.mul_mem_left z hh
    rw [scale_basic p i (C.degree t),← mul_assoc,mul_comm z,hz,one_mul] at hm
    exact hm
  rw [C.basepoint_free] at hf
  have he : incl p S 1 ∈ L := by
    rw [map_one]
    exact hf (show (1:Ring K p i) ∈ ⊤ from trivial)
  obtain ⟨_,⟨k,rfl⟩,hk⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (prodAt p S.val)) (Loc p S) I 1).mp he
  rw [mul_one,prod_basic] at hk
  exact ⟨k,hk⟩

include h g in
theorem covers_proj : ⨆ t, AlgebraicGeometry.Proj.basicOpen 𝒜 (C.new t) = ⊤ := by
  refine top_unique fun x hx => TopologicalSpace.Opens.mem_iSup.mpr ?_
  rw [← original_cover p 𝒜 h g] at hx
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  by_contra! hh
  simp only [AlgebraicGeometry.Proj.mem_basicOpen,not_not] at hh
  have hm : Ideal.span (Set.range C.new) ≤ x.asHomogeneousIdeal.toIdeal :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr hh)
  obtain ⟨k,hk⟩ := C.radical i
  exact hi (x.isPrime.mem_of_pow_mem _ (hm hk))

end Cover

end Exhaustion

end SharpPeriods.SmoothProj
