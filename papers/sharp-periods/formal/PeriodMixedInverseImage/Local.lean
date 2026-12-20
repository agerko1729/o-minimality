module

public import PeriodMixedInverseImage.Sheaf

@[expose] public section

/-!
# The retraction recognizes precisely the prescribed fiber subspaces
-/

namespace SharpPeriods.MixedInverseImage

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

/-!
## Local split presentations of a prescribed fiber subspace
-/

section i0tile

open scoped AlgebraicGeometry Classical
variable {S : Schemes.Space} {M : S.left.Modules} {U V : S.left.Opens}

structure Tile (H : Fibers M) where
  open_ : S.left.Opens
  ambient : Frame.Basis M open_
  n : ℕ
  vector : Fin n → Γ(M,open_)
  retract : Γ(M,open_) →ₗ[Γ(S.left,open_)] (Fin n → Γ(S.left,open_))
  recover : ∀i,retract (vector i)=Pi.single i 1
  span : ∀x,Schemes.origin x∈open_ → H x=Submodule.span ℂ (range fun i => sectionValue (vector i) x)

namespace Tile
open AlgebraicBundleFree.Presented
variable {H : Fibers M} (T : Tile H) {W : S.left.Opens} (h : W≤T.open_)

def v (i : Fin T.n) : Γ(M,W) := Stalk.cut M h (T.vector i)
theorem mem (i) : T.v h i ∈ H.sections W := by
  intro x hx
  rw [v,value_cut _ _ _ hx,T.span _ (h hx)]
  exact Submodule.subset_span (mem_range_self i)

def w (i : Fin T.n) : Γ(H.bundle,W) := ⟨T.v h i,T.mem h i⟩
def back := (T.ambient.frame h).constr Γ(S.left,W)
  fun i => Stalk.cutRing h ∘ T.retract (T.ambient.frame le_rfl i)

theorem scalar_cut (a : Γ(M,T.open_)) :
    T.back h (Stalk.cut M h a) = Stalk.cutRing h ∘ T.retract a := by
  have he (i) : Stalk.cut M h (T.ambient.frame le_rfl i) = T.ambient.frame h i := T.ambient.res le_rfl h i
  rw [← (T.ambient.frame le_rfl).sum_repr a]
  simp only [map_sum,cut_smul,he,map_smul,back,Module.Basis.constr_basis]
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,comp_apply,map_sum,map_mul]

theorem back_v (i : Fin T.n) : T.back h (T.v h i) = Pi.single i 1 := by
  rw [v,scalar_cut,T.recover]
  funext j
  by_cases a : i=j <;> simp [a]

def combine := Fintype.linearCombination Γ(S.left,W) (T.w h)
def out := (Map.app H.inclusion W).comp (T.combine h)
theorem gen (i : Fin T.n) : T.combine h (Pi.single i 1)=T.w h i := by
  simp [combine,Fintype.linearCombination_apply,Pi.single_apply]
theorem out_eq (i : Fin T.n) : T.out h (Pi.single i 1)=T.v h i := by
  rw [out,LinearMap.comp_apply,gen]
  rfl

theorem left : LeftInverse (T.back h) (T.out h) := by
  have he : (T.back h).comp (T.out h)=LinearMap.id := (Pi.basisFun Γ(S.left,W) (Fin T.n)).ext fun i => by
    rw [Pi.basisFun_apply,LinearMap.comp_apply,out_eq,back_v,LinearMap.id_apply]
  exact fun v => LinearMap.congr_fun he v
end Tile

end i0tile

/-!
## The retraction recognizes precisely the prescribed fiber subspaces
-/

section i0proj

open scoped AlgebraicGeometry Classical
variable {S : Schemes.Space} {M : S.left.Modules} {U V : S.left.Opens}

theorem factors (E : Frame.Basis M U) (g : Module.End Γ(S.left,U) Γ(M,U))
    {x : Schemes.Point S} (hx : Schemes.origin x∈U) (b : Dual M x) :
    ∃ t : Dual M x,∀a,t.eval a=b.eval (g a) := by
  let B := Stalk.basis E (Schemes.origin x) hx
  let u := E.frame le_rfl
  let z := B.constr ℤ fun i => Stalk.germ M _ hx (g (u i))
  have hu (i) : z (Stalk.germ M _ hx (u i)) = Stalk.germ M _ hx (g (u i)) := by
    rw [← Stalk.basis_eq E _ hx]
    exact B.constr_basis _ _ _
  refine ⟨b.comp z,fun v => ?_⟩
  rw [Dual.eq_germ _ _ hx,Dual.eq_germ _ _ hx,LinearMap.comp_apply]
  apply congrArg
  rw [← u.sum_repr v]
  simp only [map_sum,Stalk.germ_smul,map_smul,hu]

namespace Tile
variable {H : Fibers M} (T : Tile H) {W : S.left.Opens} (h : W≤T.open_)
  [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem project (a : Γ(M,W)) (ha : a∈H.sections W) : T.out h (T.back h a)=a := by
  let g := (T.out h).comp (T.back h) - LinearMap.id
  change (T.out h).comp (T.back h) a = a
  apply sub_eq_zero.mp
  change g a=0
  refine RationalMorphism.separates _ _ fun x hx b => ?_
  obtain ⟨t,ht⟩ := factors (T.ambient.restrict h) g hx b
  let e : Fibre M x →ₗ[ℂ] ℂ := LinearMap.applyₗ t
  have he : H x≤e.ker := by
    rw [T.span x (h hx),Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change t.eval (T.vector i)=0
    rw [← t.restrict h hx,← v,ht]
    change b.eval (T.out h (T.back h (T.v h i)) - T.v h i) = 0
    rw [back_v,out_eq,sub_self,Dual.zero]
  rw [Dual.zero,←ht]
  exact he (ha x hx)

theorem bijective : Bijective (T.combine h) := by
  constructor
  · intro a b he
    exact (T.left h).injective (congrArg (Map.app H.inclusion W) he)
  intro w
  let a := Map.app H.inclusion W w
  refine ⟨T.back h a,Subtype.ext ?_⟩
  exact T.project h a (show H.sections W from w).prop

def frame := (Pi.basisFun Γ(S.left,W) (Fin T.n)).map (LinearEquiv.ofBijective _ (T.bijective h))
theorem frame_eq (i : Fin T.n) : T.frame h i = T.w h i := by
  rw [frame,Module.Basis.map_apply,Pi.basisFun_apply]
  exact T.gen h i

def basis : Frame.Basis H.bundle T.open_ where
  r := T.n
  frame := fun k => T.frame k
  res a b i := by
    rw [frame_eq,frame_eq]
    apply Subtype.ext
    exact AlgebraicBundleFree.Presented.cut_cut M _ _ _
end Tile

end i0proj

end
end SharpPeriods.MixedInverseImage
