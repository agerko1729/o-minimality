module

public import PeriodMixedInverseImage.Transversality
public import PeriodMixedStrictness.Fiber

@[expose] public section

/-!
# The pulled-back bifiltration including the algebraic quotient steps
-/

namespace SharpPeriods.MixedInverseImage

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

/-!
## Principal localization of sections with fiber conditions
-/

section i0loc

open scoped AlgebraicGeometry Classical
variable {S : Schemes.Space} {M : S.left.Modules} {U V : S.left.Opens}
variable [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
namespace Fibers
open SpecializationSheaf
variable (H : Fibers M) (W : Op S) (t : Op.ring W)

omit [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] in
theorem reflects (v : Op.sections W M) (hv : take M W t v∈H.sections (Op.basic W t).val) :
    t • v∈ H.sections W.val := by
  intro x hx
  rw [value_scalar t v x hx]
  by_cases h : value t x hx=0
  · rw [h,zero_smul];exact (H x).zero_mem
  have h' := (basic_iff t x hx).mpr h
  refine (H x).smul_mem _ ?_
  rw [←value_cut (Op.basic_le W t) _ _ h']
  exact hv x h'

theorem extends_to (L : Submodule (Op.ring W) (Op.sections W M)) (h : H.sections W.val ≤ L) :
    H.sections (Op.basic W t).val ≤ extended W t L := by
  intro v hv
  obtain ⟨n,w,_,hw⟩ := SpecializationSheaf.lifts W t v
  have hh : t • w∈L := h (H.reflects W t w (hw ▸ Submodule.smul_mem _ _ hv))
  apply SpecializationAffine.cancel _ ((unit W t).pow (n+1))
  rw [pow_succ',mul_smul,hw,←SpecializationSheaf.scalar]
  exact Submodule.subset_span ⟨_,hh,rfl⟩

omit [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] in
theorem meet (A : Fibers M) : (H ⊓ A).sections W.val = H.sections W.val ⊓ A.sections W.val := by
  ext v
  exact ⟨fun a => ⟨fun x hx => (a x hx).1,fun x hx => (a x hx).2⟩,fun a x hx => ⟨a.1 x hx,a.2 x hx⟩⟩

theorem local_sum (J K L : Fibers M) (w : Op.sections W M)
    (h : ∀x∈W.val,∃a : Op.ring W,x∈(Op.basic W a).val ∧
      take M W a w ∈ J.sections (Op.basic W a).val ⊔ (K.sections (Op.basic W a).val ⊓ L.sections (Op.basic W a).val)) :
    w∈J.sections W.val ⊔ (K.sections W.val ⊓ L.sections W.val) := by
  let A := K ⊓ L
  let N := J.sections W.val ⊔ A.sections W.val
  let B := {a : Op.ring W | take M W a w ∈ J.sections (Op.basic W a).val ⊔ A.sections (Op.basic W a).val}
  have hc : Ideal.span B = ⊤ := W.property.iSup_basicOpen_eq_self_iff.mp (le_antisymm
    (iSup_le fun i => Op.basic_le W i.val) (fun x hx => by
      obtain ⟨a,hx,ha⟩ := h x hx
      rw [← K.meet _ L] at ha
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨a,ha⟩,hx⟩))
  rw [← K.meet W L]
  exact local_mem W N B hc fun a ha => sup_le (J.extends_to W a N le_sup_left) (A.extends_to W a N le_sup_right) ha
end Fibers

end i0loc

/-!
## Formation of the induced filtration commutes with pullback
-/

section i0quot

open scoped AlgebraicGeometry Schemes Classical
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom] {f : X ⟶ Y}
  {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f) (D : Image P) (E : Image Q)
variable {k : AlgebraicBundleInverse.Inverse f D.M ≅ E.M}
  (hk : AlgebraicBundleInverse.Agrees f C D E k) (hE : Rational E.F) (hD : RegularSingular D.F)
  (A : Part D.M)
open TransverseSpecialization
variable (J K L : Part D.M) (he : MixedStrictness.Induces D J K L A)

include he in
theorem from_sum (U : Op X) (V : Op Y) (h : U.val≤f.left ⁻¹ᵁ V.val) {w : Op.sections V D.M}
    (hw : w∈A.sections V) : sections f U V h k w∈(part C D E hk hE hD J).sections U ⊔
      ((part C D E hk hE hD K).sections U ⊓ (part C D E hk hE hD L).sections U) := by
  rw [he V] at hw
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
  let _ := moduleAt (M := E.M) f U V h
  rw [map_add]
  exact Submodule.add_mem_sup (carries _ _ _ _ _ _ _ _ _ _ _ ha)
    ⟨carries _ _ _ _ _ _ _ _ _ _ _ hb.1,carries _ _ _ _ _ _ _ _ _ _ _ hb.2⟩

include he in
theorem into_sum (W : Op X) :
    (part C D E hk hE hD A).sections W ≤ (part C D E hk hE hD J).sections W ⊔
      ((part C D E hk hE hD K).sections W ⊓ (part C D E hk hE hD L).sections W) := by
  intro w hw
  simp only [part,Fibers.sections_eq]
  apply Fibers.local_sum
  intro x hx
  obtain ⟨V,_,hv,⟨b⟩,_⟩ := MixedComparison.local_split A (show f.left x∈⊤ from trivial)
  obtain ⟨U,hu,h⟩ := shrink E.M (f.left ⁻¹ᵁ V.U.val) x hv
  obtain ⟨a,ha,hx'⟩ := W.property.exists_basicOpen_le (⟨x,hu⟩ : U.U.val) hx
  let U' := Op.basic W a
  have i : U'≤W := Op.basic_le W a
  have z := MixedStrictness.cuts E W _ i hw
  rw [generated C D E hk hE hD A U V h b U' ha] at z
  refine ⟨a,hx',?_⟩
  refine (Submodule.span_le.mpr ?_) z
  rintro _ ⟨j,rfl⟩
  have hw' := from_sum C D E hk hE hD A J K L he U' V.U (ha.trans h) (LinearMap.mem_range_self (Map.app A.i _) (b.frame le_rfl j))
  simp only [part,Fibers.sections_eq] at hw'
  exact hw'

include he in
theorem induces (hj : ∀x,MixedStrictness.Joint D K L x) :
    MixedStrictness.Induces E (part C D E hk hE hD J) (part C D E hk hE hD K)
      (part C D E hk hE hD L) (part C D E hk hE hD A) := by
  intro W
  refine le_antisymm (into_sum C D E hk hE hD A J K L he W) (sup_le ?_ ?_)
  · exact parts C D E hk hE hD J A (fun V => (he V).ge.trans' le_sup_left) W
  intro w hw
  refine (belongs C D E hk hE hD A _ w).mpr fun x hx => ?_
  rw [MixedStrictness.induced he (hj _)]
  exact Submodule.mem_sup_right ⟨(belongs _ _ _ _ _ _ K _ _).mp hw.1 x hx,(belongs _ _ _ _ _ _ L _ _).mp hw.2 x hx⟩

end i0quot

/-!
## The pulled-back bifiltration including the algebraic quotient steps
-/

section i0flags

open scoped AlgebraicGeometry Schemes Classical
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom] {f : X ⟶ Y}
  {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f) (D : Image P) (E : Image Q)
variable {k : AlgebraicBundleInverse.Inverse f D.M ≅ E.M}
  (hk : AlgebraicBundleInverse.Agrees f C D E k) (hE : Rational E.F) (hD : RegularSingular D.F)
  (hp : AlgebraicBundleInverse.Parallel f E.F D.F k) {l : ℕ} {depth : Fin l → ℕ}
  (B : Bifiltered D.F depth) (t : Hodge.Decomposition.Graded D.identify B)

def filtration : Bifiltered E.F depth where
  W i := part C D E hk hE hD (B.W i)
  G p := part C D E hk hE hD (B.G p)
  H i j := part C D E hk hE hD (B.H i j)
  shift := B.shift
  induced i j he := induces C D E hk hE hD _ _ _ _ (B.induced i j he)
    (fun x => MixedStrictness.lift_all D B t x (B.shift i + j) i.succ)
  increases i := parts C D E hk hE hD _ _ (B.increases i)
  decreases p := parts C D E hk hE hD _ _ (B.decreases p)
  stable i := lowers C D E hk hE hD _ _ (fun _ => le_rfl) (B.stable i) hp
  griffiths p := lowers C D E hk hE hD _ _ (B.decreases p) (B.griffiths p) hp

def Equal (A : Part D.M) (Z : Part E.M) :=
  ∀x,Z.space E.identify x = (A.space D.identify (Schemes.along f x)).comap (base C x).toLinearMap

structure Corresponds (K : Bifiltered E.F depth) : Prop where
  shift : K.shift=B.shift
  W : ∀i, Equal C D E (B.W i) (K.W i)
  G : ∀p, Equal C D E (B.G p) (K.G p)
  H : ∀i j, Equal C D E (B.H i j) (K.H i j)

theorem corresponds : Corresponds C D E B (filtration C D E hk hE hD hp B t) := by
  have he (A : Part D.M) : Equal C D E A (part C D E hk hE hD A) := space C D E A (cover C D E hk hE hD A)
  exact ⟨rfl,fun i => he (B.W i),fun p => he (B.G p),fun i j => he (B.H i j)⟩

end i0flags

end
end SharpPeriods.MixedInverseImage
