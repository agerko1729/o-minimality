module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import PeriodTransverseSpecialization.Theorem

@[expose] public section

/-!
# Subsheaves cut out by conditions on solution fibers
-/

namespace SharpPeriods.MixedInverseImage

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

/-!
## Local bases give finite free sheaf trivializations
-/

section i0basis

open scoped Classical AlgebraicGeometry
namespace Basis
variable {S : Schemes.Space} {M : S.left.Modules} {O U V : S.left.Opens}
  (T : Frame.Basis M O) (h : U ≤ O)
open CategoryTheory.Limits
def coeff := (T.frame h).equivFun
theorem frame_repr (w : Γ(M,U)) (i) : (T.frame h).repr w i = coeff T h w i := rfl
theorem frame_coeff (i) : coeff T h (T.frame h i) = Pi.single i 1 := by
  funext j
  by_cases he : i=j <;> simp [coeff,he]
theorem coeff_cut (k : V ≤ U) (s : Γ(M,U)) :
    coeff T (k.trans h) (Stalk.cut M k s) = Stalk.cutRing k ∘ coeff T h s := by
  apply (coeff T (k.trans h)).symm.injective
  rw [LinearEquiv.symm_apply_apply,coeff,Module.Basis.equivFun_symm_apply]
  conv_lhs => rw [← (T.frame h).sum_repr s,map_sum]
  exact Finset.sum_congr rfl fun i _ => (M.map_smul (homOfLE k) _ _).trans
    (congrArg (Stalk.cutRing k _ • ·) (T.res h k i))

def gen (i : Fin T.r) : Γ(S.left,U) →ₗ[Γ(S.left,U)] Γ(M,U) where
  toFun a := a • T.frame h i
  map_add' _ _ := add_smul ..
  map_smul' _ _ := mul_smul ..

def pick (i : Fin T.r) : Γ(M,U) →ₗ[Γ(S.left,U)] Γ(S.left,U) :=
  (LinearMap.proj i).comp (coeff T h).toLinearMap

theorem gen_cut (k : V ≤ U) (i : Fin T.r) (a : Γ(S.left,U)) :
    gen T (k.trans h) i (Stalk.cutRing k a) = Stalk.cut _ k (gen T h i a) := by
  have e : Stalk.cut _ k (T.frame h i) = T.frame (k.trans h) i := T.res h k i
  change Stalk.cutRing k a • T.frame (k.trans h) i = _
  rw [← e]
  exact (M.map_smul (homOfLE k) a (T.frame h i)).symm

def inject (i : Fin T.r) : Frame.One O ⟶ Frame.Local M O := ⟨{
  app V := by
    let f := ModuleCat.ofHom (gen T (leOfHom V.unop.hom) i)
    exact f
  naturality {V W} f := by
    refine ConcreteCategory.hom_ext _ _ (fun s => ?_)
    exact gen_cut T (leOfHom V.unop.hom) (leOfHom f.unop.left) i s }⟩

def proj (i : Fin T.r) : Frame.Local M O ⟶ Frame.One O := ⟨{
  app V := by
    let f := ModuleCat.ofHom (pick T (leOfHom V.unop.hom) i)
    exact f
  naturality {V W} f := by
    refine ConcreteCategory.hom_ext _ _ (fun s => ?_)
    exact congrFun (coeff_cut T (leOfHom V.unop.hom) (leOfHom f.unop.left) s) i }⟩

theorem compose (i j : Fin T.r) : inject T i ≫ proj T j = if i=j then 𝟙 _ else 0 := by
  apply Frame.scalar_bijective.1
  change coeff T le_rfl ((1 : Γ(S.left,O)) • T.frame le_rfl i) j = _
  rw [one_smul,frame_coeff T,Pi.single_apply]
  by_cases h : i=j
  · subst j; rw [ite_eq_left rfl,ite_eq_left rfl]; rfl
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]; rfl

theorem total : ∑ i, proj T i ≫ inject T i = 𝟙 _ := by
  ext V s
  let ev : (Frame.Local M O ⟶ Frame.Local M O) →+ Γ(M,V.unop.left) :=
    { toFun := fun f => (f.val.app V).hom s, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (∑ i, proj T i ≫ inject T i) = s
  rw [map_sum]
  let k := leOfHom V.unop.hom
  let w : Γ(M,V.unop.left) := s
  change ∑ i, coeff T k w i • T.frame k i = w
  simp only [← frame_repr T,Module.Basis.sum_repr]

set_option backward.isDefEq.respectTransparency false in
def trivial : Frame.Triv M O (Fin T.r) where
  hom := Sigma.desc (inject T)
  inv := ∑ i, proj T i ≫ SheafOfModules.ιFree i
  hom_inv_id := by
    apply Sigma.hom_ext
    intro i
    rw [← Category.assoc,Sigma.ι_comp_desc,Preadditive.comp_sum,Finset.sum_eq_single i]
    · simp only [← Category.assoc,compose,↓reduceIte,Category.id_comp]
      rfl
    · intro j _ hj
      simp only [← Category.assoc,compose,ite_eq_right hj.symm,zero_comp]
    simp
  inv_hom_id := by
    rw [Preadditive.sum_comp,← total T]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Category.assoc,SheafOfModules.ιFree,Sigma.ι_comp_desc]

theorem free (h : ∀ x : S.left, ∃ U : S.left.Opens, x∈U ∧ Nonempty (Frame.Basis M U)) :
    SheafOfModules.IsLocallyFree M ∧ SheafOfModules.IsFiniteType M := by
  choose U hT a using h
  let T := fun x => (a x).some
  let G (x : S.left) : (Frame.Local M (U x)).GeneratingSections :=
    { I := Fin (T x).r
      s := (Frame.Local M (U x)).freeHomEquiv (trivial (T x)).hom
      epi := by rw [Equiv.symm_apply_apply]; infer_instance }
  let q : SheafOfModules.LocalGeneratorsData M :=
    { I := S.left
      X := U
      generators := G
      coversTop := by
        intro V x hx
        refine ⟨V ⊓ U x,homOfLE inf_le_left,?_,hx,hT x⟩
        exact (Sieve.mem_ofObjects_iff U _).mpr ⟨x,⟨homOfLE inf_le_right⟩⟩ }
  refine ⟨⟨q,⟨fun x => ?_⟩⟩,⟨q,⟨fun x => ?_⟩⟩⟩
  · have he : (G x).π = (trivial (T x)).hom := Equiv.symm_apply_apply _ _
    change IsIso (G x).π
    rw [he]
    infer_instance
  · exact ⟨inferInstanceAs (Finite (Fin (T x).r))⟩


end Basis

end i0basis

/-!
## Subsheaves cut out by conditions on solution fibers
-/

section i0sheaf

open scoped AlgebraicGeometry Classical
variable {S : Schemes.Space} {M : S.left.Modules} {U V : S.left.Opens}
theorem value_add (v w : Γ(M,U)) (x : Schemes.Point S) :
    sectionValue (v+w) x = sectionValue v x + sectionValue w x := by
  ext b
  exact (b.evalMap _).map_add v w

theorem value_scalar (a : Γ(S.left,U)) (v : Γ(M,U)) (x : Schemes.Point S) (hx : Schemes.origin x∈U) :
    sectionValue (a • v) x = SpecializationSheaf.value a x hx • sectionValue v x := by
  ext b
  change b.eval _ = _ * b.eval v
  rw [Dual.eq_germ _ _ hx,Stalk.germ_smul,map_smulₛₗ,Dual.eq_germ _ _ hx]
  rfl

theorem value_cut (k : V≤U) (v : Γ(M,U)) (x : Schemes.Point S) (hx : Schemes.origin x∈V) :
    sectionValue (Stalk.cut M k v) x=sectionValue v x := LinearMap.ext fun b => b.restrict k hx v

abbrev Fibers (M : S.left.Modules) := ∀x : Schemes.Point S,Submodule ℂ (Fibre M x)

namespace Fibers
variable (H : Fibers M)

def sections (U : S.left.Opens) : Submodule Γ(S.left,U) Γ(M,U) where
  carrier := {v|∀x,Schemes.origin x∈U → sectionValue v x∈H x}
  zero_mem' x _ := by rw [show sectionValue (0 : Γ(M,U)) x = 0 from LinearMap.ext fun b => b.zero];exact (H x).zero_mem
  add_mem' hv hw x hx := by rw [value_add];exact (H x).add_mem (hv x hx) (hw x hx)
  smul_mem' a v hv x hx := by rw [value_scalar a v x hx];exact (H x).smul_mem _ (hv x hx)

def sub : M.Submodule where
  obj W := H.sections W.unop
  map {W Z} f := by
    intro v hv x hx
    change sectionValue (Stalk.cut M (leOfHom f.unop) v) x∈_
    exact (value_cut (M := M) (leOfHom f.unop) v x hx).symm ▸ hv x (leOfHom f.unop hx)
  isSheaf {W} v h := by
    intro x hx
    obtain ⟨Z,k,hZ,hx'⟩ := h _ hx
    rw [← value_cut (leOfHom k) v x hx']
    exact hZ x hx'

abbrev bundle : S.left.Modules := H.sub.toSheafOfModules
abbrev inclusion : H.bundle ⟶ M := H.sub.ι

theorem image (U : S.left.Opens) : (Map.app H.inclusion U).range = H.sections U :=
  le_antisymm (fun _ ⟨v,e⟩ => e ▸ (show H.sections U from v).prop) (fun v hv => ⟨⟨v,hv⟩,rfl⟩)

end Fibers

end i0sheaf

end
end SharpPeriods.MixedInverseImage
