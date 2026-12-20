module

public import PeriodMixedComparison.Retractions

@[expose] public section

/-!
# Regular sections of a subbundle on arbitrary opens
-/

namespace SharpPeriods.MixedComparison

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods GeometricComparison HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

/-!
## Fiberwise detection of algebraic subbundles
-/

section cDetect

open scoped Classical Topology AlgebraicGeometry Schemes
variable {S : Schemes.Space} {M N L : S.left.Modules} {U : S.left.Opens}
variable [Smooth S.hom] (X : Part M)

def Fits (a : Γ(M,U)) :=
  ∀ x, Schemes.origin x ∈ U → sectionValue a x ∈ (Map.fiber X.i x).range

omit [Smooth S.hom] in
theorem Fits.cut {a : Γ(M,U)} (h : Fits X a) {V : S.left.Opens} (k : V ≤ U) : Fits X (Stalk.cut M k a) := by
  intro x hx
  have e : sectionValue (Stalk.cut M k a) x = sectionValue a x := LinearMap.ext fun w => w.restrict k hx a
  rw [e]
  exact h x (k hx)

variable (C : Chart M) (g : C.sections →ₗ[C.ring] C.sections)

omit [Smooth S.hom] in
theorem functional {x : Schemes.Point S} (hx : x ∈ Op.locus C.U) (b : Dual M x) :
    ∃ t : Dual M x, ∀ v, t.eval v = b.eval (g v) := by
  let t := Dual.extend C.U hx C.basis fun i => b.eval (g (C.frame i))
  refine ⟨t,fun v => ?_⟩
  rw [Dual.coordinates t C.U hx C.basis,show t.vec C.U C.basis = _ from Dual.vec_extend _ _ _ _]
  conv_rhs => rw [← C.frame.sum_repr v,map_sum]
  simp only [map_smul,Dual.linear _ _ hx]

theorem detects (B : Frame.Basis X.N C.U.val) (hg : ∀ a, g (Map.app X.i C.U.val a) = 0)
    (a : C.sections) (ha : Fits X a) : g a = 0 := by
  refine RationalMorphism.frame_separates C _ _ fun x hx b => ?_
  obtain ⟨t,ht⟩ := functional C g hx b
  have e : Map.dual X.i x t = 0 := by
    apply Dual.injective C.U hx B
    funext i
    change (Map.dual X.i x t).eval (B.frame le_rfl i) = (0 : Dual X.N x).eval (B.frame le_rfl i)
    rw [Map.eval,ht,hg]
    simp only [Dual.eq_germ _ _ hx,map_zero,LinearMap.zero_apply]
  obtain ⟨w,hw⟩ := ha x hx
  have he : w (Map.dual X.i x t) = t.eval a := LinearMap.congr_fun hw t
  rw [← ht,← he,e,map_zero,Dual.eq_germ _ _ hx,map_zero,map_zero]

theorem lifts (B : Frame.Basis X.N C.U.val) (r : C.sections →ₗ[C.ring] Op.sections C.U X.N)
    (hr : LeftInverse r (Map.app X.i C.U.val)) (a : C.sections) (ha : Fits X a) :
    ∃ b, Map.app X.i C.U.val b = a := by
  let g := (Map.app X.i C.U.val).comp r - LinearMap.id
  have he (w) : g (Map.app X.i C.U.val w) = 0 := by
    simp only [g,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply,hr w,sub_self]
  exact ⟨r a,sub_eq_zero.mp (detects X C g B he a ha)⟩

end cDetect

/-!
## Regular sections of a subbundle on arbitrary opens
-/

section cFull

open scoped Classical Topology AlgebraicGeometry Schemes
variable {S : Schemes.Space} {M N L : S.left.Modules} {U : S.left.Opens}
open AlgebraicBundleFree.Presented
variable {V W : S.left.Opens} {x : S.left}
variable [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (X : Part M)

theorem sections_iff (a : Γ(M,U)) : a ∈ (Map.app X.i U).range ↔ Fits X a := by
  constructor
  · rintro ⟨b,rfl⟩ x _
    exact ⟨_,Map.section_fiber _ _ _⟩
  intro ha
  have he (x : U) : ∃ (V : S.left.Opens) (k : V ≤ U) (b : Γ(X.N,V)),
      x.val ∈ V ∧ Map.app X.i V b = Stalk.cut M k a := by
    obtain ⟨C,k,hx,⟨B⟩,r,hr⟩ := local_split X x.prop
    obtain ⟨b,hb⟩ := lifts X C B r hr _ (Fits.cut X ha k)
    exact ⟨C.U.val,k,b,hx,hb⟩
  choose V k b hx hb using he
  have hc : X.N.presheaf.IsCompatible V b := by
    intro i j
    change Stalk.cut X.N (show V i ⊓ V j ≤ V i from inf_le_left) (b i) = Stalk.cut X.N inf_le_right (b j)
    apply Sheaves.sections_injective X.i _
    rw [← Map.cut,← Map.cut,hb,hb,cut_cut,cut_cut]
  obtain ⟨v,hv,_⟩ := (RationalMorphism.sheaf X.N).existsUnique_gluing' V U (fun z => homOfLE (k z))
    (RationalMorphism.covers V hx) b hc
  refine ⟨v,(RationalMorphism.sheaf M).eq_of_locally_eq' V U (fun z => homOfLE (k z))
    (RationalMorphism.covers V hx) _ _ fun z => ?_⟩
  change Stalk.cut M (k z) _ = Stalk.cut M (k z) a
  rw [Map.cut,show Stalk.cut X.N _ v = b z from hv z,hb]

variable {P : Pair S} (D : Image P) (Y : Part D.M)

theorem flag_iff (a : Γ(D.M,U)) : a ∈ (Map.app Y.i U).range ↔
    ∀ x, Schemes.origin x ∈ U → D.identify.sectionClass a x ∈ Y.space D.identify x := by
  rw [sections_iff]
  constructor
  · intro h x hx
    obtain ⟨b,he⟩ := h x hx
    exact ⟨b,congrArg (D.identify.toDR x).symm he⟩
  intro h x hx
  obtain ⟨b,he⟩ := h x hx
  exact ⟨b,(D.identify.toDR x).symm.injective he⟩

end cFull

end
end SharpPeriods.MixedComparison
