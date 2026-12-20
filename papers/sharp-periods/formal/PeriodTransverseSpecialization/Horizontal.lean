module

public import PeriodTransverseSpecialization.SectionsOfPullback

@[expose] public section

/-!
# Comparison of all covariant derivatives on the affine site
-/

namespace SharpPeriods.TransverseSpecialization

open Set Function SpecializationRelative SpecializationPiece

set_option autoImplicit false

noncomputable section

/-!
## Restriction and descent of related vector fields
-/

section t9site

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
  (f : X ⟶ Y) (U : Op X) (V : Op Y) (h : U.val ≤ f.left ⁻¹ᵁ V.val)
variable {M : X.left.Modules} {L : Y.left.Modules}
  {U' : Op X} {V' : Op Y} (i : U' ≤ U) (j : V' ≤ V) (a : U'.val ≤ f.left ⁻¹ᵁ V'.val)
omit [Smooth Y.hom] in
theorem natural (r : Op.ring V) :
    Op.res U U' i (ring f U V h r) = ring f U' V' a (Op.res V V' j r) := by
  refine character U' fun x hx => ?_
  have hy : Schemes.along f x ∈ Op.locus V' := a hx
  have hx' : x∈Op.locus U := i hx
  exact (DFunLike.congr_fun (Op.char_res U U' i hx) _).trans
    ((ring_character f U V h hx' r).trans ((DFunLike.congr_fun (Op.char_res V V' j hy) r).symm.trans
      (ring_character f U' V' a hx _).symm))

omit [Smooth Y.hom] in
theorem section_cut (k : AlgebraicBundleInverse.Inverse f L ≅ M) (v : Op.sections V L) :
    Stalk.cut M i (sections f U V h k v) = sections f U' V' a k (Stalk.cut L j v) := by
  exact (AlgebraicBundleInverse.trans (AlgebraicBundleInverse.sections f k) i h v).trans (AlgebraicBundleInverse.narrow _ a j _ _).symm

omit [Smooth Y.hom] in
theorem related {δ : Derivation ℂ (Op.ring U) (Op.ring U)} {d : Derivation ℂ (Op.ring V) (Op.ring V)}
    (he : FormalConnection.Related (ring f U V h) d δ) :
    FormalConnection.Related (ring f U' V' a) (Op.prolong V V' j d) (Op.prolong U U' i δ) := by
  let p := ring f U' V' a
  let _ := p.toRingHom.toAlgebra
  let _ := (Op.res V V' j).toRingHom.toAlgebra
  have _ : Algebra.FormallyEtale (Op.ring V) (Op.ring V') :=
    RingHom.formallyEtale_algebraMap.mp (SpecializationSheaf.etale j)
  have _ : IsScalarTower ℂ (Op.ring V') (Op.ring U') :=
    IsScalarTower.of_algebraMap_eq fun r => (p.commutes r).symm
  have eq : (Op.prolong U U' i δ).compAlgebraMap (Op.ring V') =
      (Algebra.linearMap (Op.ring V') (Op.ring U')).compDer (Op.prolong V V' j d) := by
    refine Fields.determined (K := Op.ring V) fun r => ?_
    change Op.prolong U U' i δ (ring f U' V' a (Op.res V V' j r)) =
      ring f U' V' a (Op.prolong V V' j d (Op.res V V' j r))
    rw [← natural f U V h i j a,Op.related,Op.related,he,natural f U V h i j a]
  exact fun r => DFunLike.congr_fun eq r

omit [Smooth Y.hom] in
theorem factors (D : Chart M) (C : Chart L) (g : D.U.val ≤ f.left ⁻¹ᵁ C.U.val) :
    AlgebraicBundleRestriction.Factors f D C (ring f D.U C.U g) := by
  funext y
  let p := FreeConnection.read y
  have hx := Op.mem D.U p
  have hy : Schemes.along f (Op.point D.U p)∈Op.locus C.U := g hx
  have eq : p.comp (ring f D.U C.U g) = Op.char C.U hy := by
    ext v
    exact (congrArg (fun q : D.ring →ₐ[ℂ] ℂ => q (ring f D.U C.U g v)) (Op.char_point D.U p).symm).trans
      (ring_character f D.U C.U g hx v)
  change Schemes.along f (Op.point D.U (p.comp (AlgHom.id _ _))) = Op.point C.U (p.comp _)
  rw [AlgHom.comp_id,eq,Op.point_char]

end t9site

/-!
## Comparison of all covariant derivatives on the affine site
-/

section t9descent

open FormalConnection
variable {R N : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup N] [Module R N]

theorem covariant (A : Flat R N) {n : ℕ} {t : Fin n → R} {d : Fin n → Derivation ℂ R R}
    (C : Variation.Coordinates t d) (δ : Derivation ℂ R R) (v : N) :
    A.apply δ v = ∑ i,δ (t i) • A.apply (d i) v := by
  let k : Derivation ℂ R R →ₗ[R] N :=
    { toFun := fun u => A.apply u v
      map_add' u w := by rw [map_add,AddMonoidHom.add_apply]
      map_smul' a u := by rw [map_smul,AddMonoidHom.smul_apply,RingHom.id_apply] }
  have eq := AlgebraicBundleInverse.Parameter.decompose (AffineArithmetic.coframe C) δ
  rw [AffineArithmetic.component] at eq
  have he := congrArg k eq
  simp only [map_sum,map_smul] at he
  exact he

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
  (f : X ⟶ Y) (U : Op X) (V : Op Y) (h : U.val ≤ f.left ⁻¹ᵁ V.val)
variable {M : X.left.Modules} {L : Y.left.Modules}
  {U' : Op X} {V' : Op Y} (i : U' ≤ U) (j : V' ≤ V) (a : U'.val ≤ f.left ⁻¹ᵁ V'.val)
variable {F : Connection M} {G : Connection L} {k : AlgebraicBundleInverse.Inverse f L ≅ M}
  (hk : AlgebraicBundleInverse.Parallel f F G k)
include hk
omit [Smooth Y.hom] in
theorem parallel (D : Chart M) (C : Chart L) (g : D.U.val ≤ f.left ⁻¹ᵁ C.U.val) :
    letI := moduleAt (M := M) f D.U C.U g
    Pulls (ring f D.U C.U g) (G.affine C.U) (sections f D.U C.U g k) (F.affine D.U) := by
  let _ := moduleAt (M := M) f D.U C.U g
  intro δ d he v
  have hh := hk D C (ring f D.U C.U g) g (factors f D C g) δ v
  rw [covariant (G.affine C.U) C.coordinates d v,map_sum]
  simp only [sections_scalar,← he _]
  exact hh

variable [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree L] [SheafOfModules.IsFiniteType L]
theorem all_pulls : letI := moduleAt (M := M) f U V h
    Pulls (ring f U V h) (G.affine V) (sections f U V h k) (F.affine U) := by
  let _ := moduleAt (M := M) f U V h
  intro δ d he v
  refine RationalMorphism.separates _ _ fun x hx b => ?_
  obtain ⟨D,C,q,hx',i,j,a,_⟩ := AlgebraicBundleRestriction.charts (M := M) (N := L) f h _ hx
  have i' : D.U ≤ U := i
  have j' : C.U ≤ V := j
  rw [← b.restrict i hx',← b.restrict i hx' (sections f U V h k _)]
  apply congrArg
  rw [F.res i' (Op.related U D.U i' δ),section_cut f U V h i' j' a k,
    section_cut f U V h i' j' a k,G.res j' (Op.related V C.U j' d)]
  exact parallel f hk D C a _ _ (related f U V h i' j' a he) _

end t9descent

end
end SharpPeriods.TransverseSpecialization
