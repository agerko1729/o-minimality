module

public import PeriodMixedInverseImage.Betti

@[expose] public section

/-!
# Algebraic subbundles along every compatible map of smooth period strata
-/

namespace SharpPeriods.MixedInverseImage

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

/-!
## Pulling back a local section frame and its retraction
-/

section i0gen

open scoped AlgebraicGeometry Schemes Classical
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom] {f : X ⟶ Y}
  {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f) (D : Image P) (E : Image Q)
variable {k : AlgebraicBundleInverse.Inverse f D.M ≅ E.M}
  (hk : AlgebraicBundleInverse.Agrees f C D E k) (hE : Rational E.F) (hD : RegularSingular D.F)
  (U : Chart E.M) (V : Chart D.M) (h : U.U.val ≤ f.left ⁻¹ᵁ V.U.val)
open TransverseSpecialization

def copied (k : AlgebraicBundleInverse.Inverse f D.M ≅ E.M) : V.sections →+ U.sections :=
  AlgebraicBundleInverse.at' (AlgebraicBundleInverse.sections f k) h
theorem scalar (a : V.ring) (v : V.sections) :
    copied D E U V h k (a • v) = ring f U.U V.U h a • copied D E U V h k v :=
  sections_scalar f _ _ _ k a v

include hk hE hD in
theorem basis : ∃ b : Module.Basis (Fin V.r) U.ring U.sections,
    ∀i,b i=copied D E U V h k (V.frame i) := by
  let r := ring f U.U V.U h
  obtain ⟨t,_,ht⟩ := AlgebraicBundleInverse.formula f _ (matching f C D E hk) hE hD U V r h (TransverseSpecialization.factors f U V h)
  let b := (Pi.basisFun U.ring (Fin V.r)).map
    ((AlgebraicBundleInverse.Parameter.equivalence t).trans U.frame.equivFun.symm)
  refine ⟨b,fun i => ?_⟩
  apply U.frame.equivFun.injective
  rw [show copied D E U V h k (V.frame i) = _ from ht _,AlgebraicBundleInverse.represented,
    AlgebraicBundleInverse.specified]
  simp only [b,Module.Basis.map_apply,Pi.basisFun_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

include hk hE hD in
theorem retract {n : ℕ} (a : V.sections →ₗ[V.ring] (Fin n → V.ring)) :
    ∃ z : U.sections →ₗ[U.ring] (Fin n → U.ring),
      ∀v,z (copied D E U V h k v)=ring f U.U V.U h ∘ a v := by
  obtain ⟨b,hb⟩ := basis C D E hk hE hD U V h
  let z := b.constr U.ring fun i => ring f U.U V.U h ∘ a (V.frame i)
  refine ⟨z,fun v => ?_⟩
  rw [← V.frame.sum_repr v]
  simp only [map_sum,scalar,map_smul,← hb,z,Module.Basis.constr_basis]
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,comp_apply,smul_eq_mul,map_sum,map_mul]

end i0gen

/-!
## Algebraic subbundles along every compatible map of smooth period strata
-/

section i0pres

open scoped AlgebraicGeometry Schemes Classical
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom] {f : X ⟶ Y}
  {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f) (D : Image P) (E : Image Q)
variable {k : AlgebraicBundleInverse.Inverse f D.M ≅ E.M}
  (hk : AlgebraicBundleInverse.Agrees f C D E k) (hE : Rational E.F) (hD : RegularSingular D.F)
  (U : Chart E.M) (V : Chart D.M) (h : U.U.val ≤ f.left ⁻¹ᵁ V.U.val)
variable (A : Part D.M) (B : Frame.Basis A.N V.U.val)
def lifts (k : AlgebraicBundleInverse.Inverse f D.M ≅ E.M) (i : Fin B.r) : U.sections :=
  copied D E U V h k (Map.app A.i V.U.val (B.frame le_rfl i))

include hk in
theorem generates (x : Schemes.Point X) (hx : x∈Op.locus U.U) :
    fibers C D E A x = Submodule.span ℂ (range fun i => sectionValue (lifts D E U V h A B k i) x) := by
  have hy : Schemes.along f x∈Op.locus V.U := h hx
  let a := dr C E x
  apply Submodule.map_injective_of_injective a.injective
  change Submodule.map a.toLinearMap (Submodule.comap a.toLinearMap _) = _
  rw [Submodule.map_comap_eq_of_surjective a.surjective,Part.space,
    Map.Frame.spans _ _ _ B hy,Submodule.map_span,←Set.range_comp]
  apply congrArg
  apply congrArg
  funext i
  exact (TransverseSpecialization.agreement f U.U V.U h C D E hk _ x hx).symm

include hk hE hD in
theorem local_tile : ∃z : U.sections →ₗ[U.ring] (Fin B.r → U.ring),
    ∀i,z (lifts D E U V h A B k i)=Pi.single i 1 := by
  obtain ⟨s,hs⟩ := SpecializationSheaf.split A V.U
  let a := (B.frame le_rfl).equivFun.toLinearMap.comp s
  obtain ⟨z,hz⟩ := retract C D E hk hE hD U V h a
  have hb (i : Fin B.r) : z (lifts D E U V h A B k i)=Pi.single i 1 := by
    rw [lifts,hz]
    change TransverseSpecialization.ring f U.U V.U h ∘ (B.frame le_rfl).equivFun (s (Map.app _ _ _)) = _
    rw [hs]
    funext j
    by_cases hi : i=j <;> simp [hi]
  exact ⟨z,hb⟩

def tile : Tile (fibers C D E A) :=
  ⟨U.U.val,U.basis,B.r,lifts D E U V h A B k,(local_tile C D E hk hE hD U V h A B).choose,
    (local_tile C D E hk hE hD U V h A B).choose_spec,fun x hx => generates C D E hk U V h A B x hx⟩

include hk hE hD in
theorem cover : (fibers C D E A).Covered := by
  intro x
  obtain ⟨V,_,hv,⟨B⟩,_⟩ := MixedComparison.local_split A (show f.left x∈⊤ from trivial)
  obtain ⟨U,hu,h⟩ := shrink E.M (f.left ⁻¹ᵁ V.U.val) x hv
  exact ⟨tile C D E hk hE hD U V h A B,hu⟩

def part := (fibers C D E A).part (cover C D E hk hE hD A)

end i0pres

end
end SharpPeriods.MixedInverseImage
