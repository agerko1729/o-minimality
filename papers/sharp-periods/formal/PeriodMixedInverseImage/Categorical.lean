module

public import PeriodMixedInverseImage.Subbundle

@[expose] public section

/-!
# The unique isomorphism from the inverse image of each flag
-/

namespace SharpPeriods.MixedInverseImage

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

/-!
## The adjoint morphism on subbundles
-/

section i0inc

open scoped AlgebraicGeometry Schemes Classical
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom] {f : X ⟶ Y}
  {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f) (D : Image P) (E : Image Q)
variable {k : AlgebraicBundleInverse.Inverse f D.M ≅ E.M}
  (hk : AlgebraicBundleInverse.Agrees f C D E k) (hE : AlgebraicBundle.Rational E.F) (hD : RegularSingular D.F)
  (A : Part D.M)
open AlgebraicBundleInverse AlgebraicBundleRestriction
variable (V : Y.left.Opens)

include hk in
theorem into (s : Γ(A.N,V)) :
    (show Γ(E.M,f.left ⁻¹ᵁ V) from Map.app (A.i ≫ sections f k) V s)
      ∈ (fibers C D E A).sections (f.left ⁻¹ᵁ V) := by
  intro x hx
  let v := Map.app A.i V s
  change base C x (E.identify.sectionClass ((sections f k).app V v : Γ(E.M,f.left ⁻¹ᵁ V)) x) ∈ A.space D.identify (Schemes.along f x)
  have e : base C x (E.identify.sectionClass (at' (sections f k) le_rfl v) x) =
      D.identify.sectionClass v (Schemes.along f x) := by
    refine LinearMap.ext fun b => ?_
    change E.period _ x ((C.toCycle x).symm b) = D.period v _ b
    exact (hk _ _ le_rfl v x hx ((C.toCycle x).symm b)).trans
      (congrArg (D.period v _) ((C.toCycle x).apply_symm_apply b))
  rw [←at_top,e]
  exact Map.section_mem A.i _ D.identify s

def component : Γ(A.N,V) →ₗ[Γ(Y.left,V)] Γ(forward (M := (fibers C D E A).bundle) f,V) where
  toFun s := ⟨_,into C D E hk A V s⟩
  map_add' s t := Subtype.ext ((Map.app (A.i ≫ sections f k) V).map_add s t)
  map_smul' a s := Subtype.ext ((Map.app (A.i ≫ sections f k) V).map_smul a s)

def arrow : A.N ⟶ forward (M := (fibers C D E A).bundle) f :=
  assemble (component C D E hk A) (fun i s => Subtype.ext (Map.cut (A.i ≫ sections f k) i s).symm)

theorem square : arrow C D E hk A ≫ (Scheme.Modules.pushforward f.left).map (fibers C D E A).inclusion =
    A.i ≫ sections f k := by
  refine Scheme.Modules.hom_ext _ _ fun W => ?_
  ext v
  rfl

end i0inc

/-!
## The unique isomorphism from the inverse image of each flag
-/

section i0iso

open scoped AlgebraicGeometry Schemes Classical
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom] {f : X ⟶ Y}
  {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f) (D : Image P) (E : Image Q)
variable {k : AlgebraicBundleInverse.Inverse f D.M ≅ E.M}
  (hk : AlgebraicBundleInverse.Agrees f C D E k) (hE : AlgebraicBundle.Rational E.F) (hD : RegularSingular D.F)
  (A : Part D.M)
open AlgebraicBundleInverse

include hE hD in
theorem patches : Covers (arrow C D E hk A) := by
  intro x
  obtain ⟨V,_,hv,⟨B⟩,_⟩ := MixedComparison.local_split A (show f.left x∈⊤ from trivial)
  obtain ⟨U,hu,h⟩ := shrink E.M (f.left ⁻¹ᵁ V.U.val) x hv
  let T := tile C D E hk hE hD U V h A B
  refine ⟨⟨U.U.val,V.U.val,h,B,fun i => T.frame i,?_⟩,hu⟩
  intro W i j
  apply Subtype.ext
  change (fibers C D E A).inclusion.app W (T.frame i j) =
    (fibers C D E A).inclusion.app W (at' (arrow C D E hk A) _ _)
  rw [←post,square]
  exact (congrArg (Map.app (fibers C D E A).inclusion W) (T.frame_eq i j)).trans
    (trans (sections f k) i h (Map.app A.i V.U.val (B.frame le_rfl j)))

def Pulled (k : Inverse f D.M ≅ E.M) (A : Part D.M) (B : Part E.M) :=
  ∃! b : Inverse f A.N ≅ B.N, b.hom ≫ B.i = (Scheme.Modules.pullback f.left).map A.i ≫ k.hom

theorem pulled : Pulled D E k A (part C D E hk hE hD A) := by
  let j := (fibers C D E A).inclusion
  let p := arrow C D E hk A
  have _ : IsIso (adjoint p) := AlgebraicBundleInverse.iso (patches C D E hk hE hD A)
  let a := Scheme.Modules.pullbackPushforwardAdjunction f.left
  have hp : a.homEquiv _ _ (adjoint p) = p := Equiv.apply_symm_apply _ _
  have e : adjoint p ≫ j = (Scheme.Modules.pullback f.left).map A.i ≫ k.hom := by
    apply (a.homEquiv A.N E.M).injective
    rw [a.homEquiv_naturality_right,hp,a.homEquiv_naturality_left]
    exact square C D E hk A
  let z := asIso (adjoint p)
  have _ : Mono j := inferInstanceAs (Mono (part C D E hk hE hD A).i)
  change ∃! b : Inverse f A.N ≅ (fibers C D E A).bundle,b.hom ≫ j = _
  refine ⟨z,e,fun y hy => Iso.ext ?_⟩
  exact (cancel_mono j).mp (hy.trans e.symm)

end i0iso

end
end SharpPeriods.MixedInverseImage
