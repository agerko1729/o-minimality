module

public import PeriodProjectivePair.Choice
public import PeriodProjectivePair.Graded
public import PeriodSmoothProjective.Geometry

@[expose] public section

/-!
# The diagrams and their arrows agree with the original projective schemes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj.Pair

open scoped BigOperators

open MvPolynomial Koszul AlgebraicGeometry CategoryTheory

namespace Common

variable {J ι K : Type} [LinearOrder ι] [Fintype ι] [Field K] {R : J → Type}
  [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {p : ∀ j, ι → R j}
  (C : Common K p) (Z : ∀ j, ℕ → Submodule K (R j)) [∀ j, GradedRing (Z j)]
  (h : ∀ j, Proj.Standard K (p j) (Z j)) {i j : J} (g : Map K (p i) (p j)) (S : Face C.Size)

theorem prod_map : g.hom (prodAt (C.cover i).new S.val) = prodAt (C.cover j).new S.val :=
  (C.changed g).prod S

def restriction : Proj.Homogeneous K (C.cover i).new (Z i) S →+*
    Proj.Homogeneous K (C.cover j).new (Z j) S := g.awayMap (h i) (h j) (C.prod_map g S)

theorem chart_pull (x : Proj.Homogeneous K (C.cover i).new (Z i) S) :
    (C.changed g).charts S ((C.cover i).equiv (Z i) (h i) S x) =
      (C.cover j).equiv (Z j) (h j) S (C.restriction Z h g S x) := by
  let ui := prodAt (C.cover i).new S.val
  let uj := prodAt (C.cover j).new S.val
  have hi : ui ∈ Z i ((C.d+1)*S.val.card) := (C.cover i).product_degree _ (h i) _
  have hj : uj ∈ Z j ((C.d+1)*S.val.card) := (C.cover j).product_degree _ (h j) _
  let a : Proj.Loc (C.cover i).new S →ₐ[K] Proj.Loc (C.cover j).new S := (C.changed g).ambient S
  have he (r) : a (Proj.incl (C.cover i).new S r) = Proj.incl (C.cover j).new S (g.hom r) :=
    (C.changed g).value_incl S r
  apply Subtype.ext
  change a x.val = (C.restriction Z h g S x).val
  obtain ⟨k,v,hv,rfl⟩ := HomogeneousLocalization.Away.mk_surjective (Z i) hi x
  rw [restriction,g.fraction (h i) (h j) (C.prod_map g S) hi hj]
  apply (IsLocalization.Away.algebraMap_pow_isUnit uj k (S := Proj.Loc (C.cover j).new S)).mul_left_cancel
  have hn := congrArg a ((C.cover i).fraction (Z i) (h i) S k v hv)
  rw [map_mul,map_pow,he,he,C.prod_map g S] at hn
  exact hn.trans ((C.cover j).fraction (Z j) (h j) S k _ ((g.graded (h i) (h j)).map_mem hv)).symm

theorem scheme_pull :
    (C.cover j).spec (Z j) (h j) S ≫ g.scheme (h i) (h j) =
      Spec.map (CommRingCat.ofHom ((C.changed g).charts S).toRingHom) ≫ (C.cover i).spec (Z i) (h i) S := by
  have he : CommRingCat.ofHom ((C.cover i).equiv (Z i) (h i) S).toRingHom ≫
      CommRingCat.ofHom ((C.changed g).charts S).toRingHom =
      CommRingCat.ofHom (C.restriction Z h g S) ≫ CommRingCat.ofHom ((C.cover j).equiv (Z j) (h j) S).toRingHom := by
    apply CommRingCat.hom_ext
    ext x : 1
    exact C.chart_pull Z h g S x
  symm
  rw [Cover.spec,← Category.assoc,← Spec.map_comp,he,Spec.map_comp,Category.assoc,restriction,← g.map_away,
    Cover.spec,Category.assoc]

theorem preimage :
    g.scheme (h i) (h j) ⁻¹ᵁ ((C.cover i).spec (Z i) (h i) S).opensRange =
      ((C.cover j).spec (Z j) (h j) S).opensRange := by
  rw [Cover.opensRange,Cover.opensRange,Map.scheme,AlgebraicGeometry.Proj.map_preimage_basicOpen]
  exact congrArg _ (C.prod_map g S)

end Common

end SharpPeriods.SmoothProj.Pair
