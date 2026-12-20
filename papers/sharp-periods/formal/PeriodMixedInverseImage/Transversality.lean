module

public import PeriodMixedInverseImage.Subbundle

@[expose] public section

/-!
# Griffiths transversality and flatness under inverse image
-/

namespace SharpPeriods.MixedInverseImage

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

/-!
## Generating and testing sections of the pulled subbundle
-/

section i0sections

open scoped AlgebraicGeometry Schemes Classical
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom] {f : X ⟶ Y}
  {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f) (D : Image P) (E : Image Q)
variable {k : AlgebraicBundleInverse.Inverse f D.M ≅ E.M}
  (hk : AlgebraicBundleInverse.Agrees f C D E k) (hE : Rational E.F) (hD : RegularSingular D.F)
  (A : Part D.M)
open TransverseSpecialization
theorem belongs (U : Op X) (w : Op.sections U E.M) :
    w∈(part C D E hk hE hD A).sections U ↔ Tests f U C D E A w := by
  rw [part,Fibers.sections_eq,criterion]

theorem carries (U : Op X) (V : Op Y) (h : U.val≤f.left ⁻¹ᵁ V.val) (v : Op.sections V D.M) (hv : v∈A.sections V) :
    sections f U V h k v ∈ (part C D E hk hE hD A).sections U := by
  refine (belongs C D E hk hE hD A _ _).mpr fun x hx => ?_
  rw [agreement f U V h C D E hk v x hx]
  exact (MixedComparison.flag_iff D A _).mp hv _ (h hx)

theorem parts (A' : Part D.M) (e : A≤A') : part C D E hk hE hD A ≤ part C D E hk hE hD A' := by
  intro U v hv
  rw [belongs] at hv ⊢
  exact fun x h => Part.le_space D.identify _ _ e _ (hv x h)

variable (U : Chart E.M) (V : Chart D.M) (h : U.U.val ≤ f.left ⁻¹ᵁ V.U.val) (B : Frame.Basis A.N V.U.val)

theorem generated (W : Op X) (i : W.val≤U.U.val) :
    (part C D E hk hE hD A).sections W = Submodule.span (Op.ring W)
    (range fun j => sections f W V.U (i.trans h) k (Map.app A.i V.U.val (B.frame le_rfl j))) := by
  let T := tile C D E hk hE hD U V h A B
  have eq (j : Fin B.r) : Map.app (fibers C D E A).inclusion W.val (T.frame i j) =
      sections f W V.U (i.trans h) k (Map.app A.i V.U.val (B.frame le_rfl j)) := by
    have e := congrArg (Map.app (fibers C D E A).inclusion W.val) (T.frame_eq i j)
    exact e.trans (AlgebraicBundleInverse.trans (AlgebraicBundleInverse.sections f k) i h _)
  change (Map.app (fibers C D E A).inclusion W.val).range = _
  rw [LinearMap.range_eq_map,←(T.frame i).span_eq,Submodule.map_span,← Set.range_comp]
  exact congrArg (Submodule.span (Op.ring W)) (congrArg Set.range (funext eq))

theorem restricted (U : Op X) (V : Op Y) (h : U.val≤f.left ⁻¹ᵁ V.val) (hp : Surjective (ring f U V h)) :
    letI := moduleAt (M := E.M) f U V h
    ∀w, w∈(part C D E hk hE hD A).sections U ↔ w∈(A.sections V).map (sections f U V h k) :=
  fun w => (belongs _ _ _ _ _ _ _ _ _).trans (TransverseSpecialization.fibers f U V h C D E hk hp A w).symm

end i0sections

/-!
## Griffiths transversality and flatness under inverse image
-/

section i0grad

open scoped AlgebraicGeometry Schemes Classical
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom] {f : X ⟶ Y}
  {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f) (D : Image P) (E : Image Q)
variable {k : AlgebraicBundleInverse.Inverse f D.M ≅ E.M}
  (hk : AlgebraicBundleInverse.Agrees f C D E k) (hE : Rational E.F) (hD : RegularSingular D.F)
  (A : Part D.M)
open TransverseSpecialization
variable (B : Part D.M) (hi : A≤B) (hg : A.Lowers B D.F)
  (hp : AlgebraicBundleInverse.Parallel f E.F D.F k)
include hg hp hi

theorem local_lowers (U : Chart E.M) (V : Chart D.M) (h : U.U.val ≤ f.left ⁻¹ᵁ V.U.val)
    (b : Frame.Basis A.N V.U.val) (δ : Derivation ℂ U.ring U.ring) :
    MapsTo ((E.F.affine U.U).apply δ) ((part C D E hk hE hD A).sections U.U)
      ((part C D E hk hE hD B).sections U.U) := by
  let Z := (part C D E hk hE hD B).sections U.U
  have he := generated C D E hk hE hD A U V h b U.U le_rfl
  let r := ring f U.U V.U h
  intro v hv
  change (E.F.affine U.U).apply δ v∈Z
  rw [he] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    let a := Map.app A.i _ (b.frame le_rfl i)
    have eq := hp U V r h (TransverseSpecialization.factors f U V h) δ a
    change (E.F.affine U.U).apply δ (AlgebraicBundleInverse.at' _ h a) ∈ Z
    rw [eq]
    refine Z.sum_mem fun j _ => Z.smul_mem _ ?_
    exact carries C D E hk hE hD B U.U V.U h _ (hg V.U _ _)
  | zero => rw [map_zero];exact Z.zero_mem
  | add v w _ _ hv hw => rw [map_add];exact Z.add_mem hv hw
  | smul a v hv hd =>
    rw [FormalConnection.Flat.leibniz]
    exact Z.add_mem (Z.smul_mem _ (parts C D E hk hE hD A B hi U.U (he.ge hv))) (Z.smul_mem _ hd)

theorem lowers : (part C D E hk hE hD A).Lowers (part C D E hk hE hD B) E.F := by
  intro W δ a
  let v := Map.app (part C D E hk hE hD A).i _ a
  have hv : v∈(part C D E hk hE hD A).sections W := ⟨a,rfl⟩
  apply (MixedComparison.flag_iff E _ _).mpr
  intro x hx
  obtain ⟨V,_,hv',⟨b⟩,_⟩ := MixedComparison.local_split A (show f.left (Schemes.origin x)∈⊤ from trivial)
  obtain ⟨U,hu,h⟩ := shrink E.M (W.val ⊓ f.left ⁻¹ᵁ V.U.val) (Schemes.origin x) ⟨hx,hv'⟩
  have i : U.U≤W := h.trans inf_le_left
  have ha := local_lowers C D E hk hE hD A B hi hg hp U V (h.trans inf_le_right) b (Op.prolong W U.U i δ)
    (MixedStrictness.cuts E W _ i hv)
  have ht := (MixedComparison.flag_iff E _ _).mp ha x hu
  rw [← E.F.res i (Op.related W U.U i δ)] at ht
  have e' (u : Op.sections W E.M) : E.identify.sectionClass (Stalk.cut E.M i u) x = E.identify.sectionClass u x :=
    MixedStrictness.cut E x W hx i hu u
  rw [e'] at ht
  exact ht

end i0grad

end
end SharpPeriods.MixedInverseImage
