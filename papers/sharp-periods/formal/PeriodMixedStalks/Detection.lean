module

public import PeriodMixedStalks.Selector
public import PeriodMixedStalks.Affine

@[expose] public section

/-!
# The algebraic image of a horizontal morphism is detected on the complex fibers
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeBundles HodgeComparison AlgebraicBundleFree.Stalks
variable {S : Schemes.Space} {M N : S.left.Modules} {U V : S.left.Opens}

variable (f : M ⟶ N) [Smooth S.hom]

variable {F : Connection M} {G : Connection N}

abbrev belongs (f : M ⟶ N) (v : Γ(N,U)) :=
  ∀ x, Schemes.origin x ∈ U → sectionValue v x ∈ (Map.fiber f x).range

theorem annihilates (C : Chart N) (B : Frame.Basis M C.U.val) (t : C.sections →ₗ[C.ring] C.sections)
    (he : ∀ v,t (Map.app f C.U.val v) = 0) (s : C.sections) (h : belongs f s) : t s = 0 := by
  refine RationalMorphism.frame_separates C _ _ fun x hx d => ?_
  obtain ⟨b,hb⟩ := MixedComparison.functional C t hx d
  have e : Map.dual f x b = 0 := by
    apply Dual.injective C.U hx B
    funext i
    change (Map.dual f x b).eval (B.frame le_rfl i) = (0 : Dual M x).eval (B.frame le_rfl i)
    rw [Map.eval,hb,he]
    simp only [Dual.eq_germ _ _ hx,map_zero,LinearMap.zero_apply]
  obtain ⟨w,hw⟩ := h x hx
  have hd : w (Map.dual f x b) = b.eval s := LinearMap.congr_fun hw b
  rw [← hb,← hd,e,map_zero,Dual.eq_germ _ _ hx,map_zero,map_zero]

variable
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]

theorem local_image (hf : RationalMorphism.Flat G F f) (v : Γ(N,U)) (h : belongs f v) (z : S.left) (hz : z ∈ U) :
    ∃ (V : S.left.Opens) (k : V ≤ U), z ∈ V ∧ Stalk.cut N k v ∈ (Map.app f V).range := by
  obtain ⟨C,k,hk,⟨B⟩,t,ht⟩ := choose_near f hf z hz
  let w := Stalk.cut N k v
  let g := (Map.app f C.U.val).comp t - LinearMap.id
  have he : ∀ s,g (Map.app f C.U.val s) = 0 := fun s => sub_eq_zero.mpr (ht s)
  have e : g w = 0 := annihilates f C B g he w (fun x hx => (restrict_value x k hx v).symm ▸ h x (k hx))
  exact ⟨C.U.val,k,hk,t w,sub_eq_zero.mp e⟩

theorem affine_image (hf : RationalMorphism.Flat G F f) (hU : IsAffineOpen U) (v : Γ(N,U)) :
    v ∈ (Map.app f U).range ↔ belongs f v := by
  constructor
  · rintro ⟨a,rfl⟩ x _
    exact ⟨_,Map.section_fiber _ _ _⟩
  intro h
  obtain ⟨w,_,hw⟩ := affine_lift f (fun _ => ⊤) hU v fun z hz => by
    obtain ⟨V,k,hk,a,ha⟩ := local_image f hf v h z hz
    exact ⟨V,k,hk,a,fun _ _ => Submodule.mem_top,ha⟩
  exact ⟨w,hw⟩

end SharpPeriods.MixedStalks
