module

public import PeriodGeometricGlue.Basis

@[expose] public section

/-!
# Finite local freeness on the whole smooth base
-/

namespace SharpPeriods.GeometricGlue

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods ApparentPeriods

set_option autoImplicit false

noncomputable section

/-!
## Trivializations on the localized sites
-/

section gFree

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

variable {P} {U V : S.left.Opens} {x : Schemes.Point S}
namespace Tile
variable (T : Tile P) (h : U ≤ T.O)
open CategoryTheory.Limits

def gen (i : Fin T.r) : Γ(S.left,U) →ₗ[Γ(S.left,U)] Γ(sheaf P,U) where
  toFun a := a • T.frame h i
  map_add' _ _ := add_smul ..
  map_smul' _ _ := mul_smul ..

def pick (i : Fin T.r) : Γ(sheaf P,U) →ₗ[Γ(S.left,U)] Γ(S.left,U) :=
  (LinearMap.proj i).comp (T.coeff h).toLinearMap

theorem gen_cut (k : V ≤ U) (i : Fin T.r) (a : Γ(S.left,U)) :
    T.gen (k.trans h) i (Stalk.cutRing k a) = Stalk.cut _ k (T.gen h i a) := by
  have e : Stalk.cut _ k (T.frame h i) = T.frame (k.trans h) i := T.basis.res h k i
  change Stalk.cutRing k a • T.frame _ i = _
  rw [← e]
  exact ((res P k).map_smulₛₗ a (T.frame h i)).symm

def inject (i : Fin T.r) : Frame.One T.O ⟶ Frame.Local (sheaf P) T.O := ⟨{
  app V := by
    let f := ModuleCat.ofHom (T.gen (leOfHom V.unop.hom) i)
    exact f
  naturality {V W} f := by
    refine ConcreteCategory.hom_ext _ _ (fun s => ?_)
    exact T.gen_cut (leOfHom V.unop.hom) (leOfHom f.unop.left) i s }⟩

def proj (i : Fin T.r) : Frame.Local (sheaf P) T.O ⟶ Frame.One T.O := ⟨{
  app V := by
    let f := ModuleCat.ofHom (T.pick (leOfHom V.unop.hom) i)
    exact f
  naturality {V W} f := by
    refine ConcreteCategory.hom_ext _ _ (fun s => ?_)
    exact congrFun (T.coeff_cut (leOfHom V.unop.hom) (leOfHom f.unop.left) s) i }⟩

theorem compose (i j : Fin T.r) : T.inject i ≫ T.proj j = if i=j then 𝟙 _ else 0 := by
  apply Frame.scalar_bijective.1
  change T.coeff le_rfl ((1 : Γ(S.left,T.O)) • T.frame le_rfl i) j = _
  rw [one_smul,T.frame_coeff,Pi.single_apply]
  by_cases h : i=j
  · subst j; rw [ite_eq_left rfl,ite_eq_left rfl]; rfl
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]; rfl

theorem total : ∑ i, T.proj i ≫ T.inject i = 𝟙 _ := by
  ext V s
  let ev : (Frame.Local (sheaf P) T.O ⟶ Frame.Local (sheaf P) T.O) →+ Γ(sheaf P,V.unop.left) :=
    { toFun := fun f => (f.val.app V).hom s, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (∑ i, T.proj i ≫ T.inject i) = s
  rw [map_sum]
  let k := leOfHom V.unop.hom
  let w : Γ(sheaf P,V.unop.left) := s
  change ∑ i, T.coeff k w i • T.frame k i = w
  simp only [← T.frame_repr,Module.Basis.sum_repr]

set_option backward.isDefEq.respectTransparency false in
def trivial : Frame.Triv (sheaf P) T.O (Fin T.r) where
  hom := Sigma.desc T.inject
  inv := ∑ i, T.proj i ≫ SheafOfModules.ιFree i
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
    rw [Preadditive.sum_comp,← T.total]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Category.assoc,SheafOfModules.ιFree,Sigma.ι_comp_desc]
end Tile

end gFree

/-!
## Finite local freeness on the whole smooth base
-/

section gLocalFree

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

variable {P}
theorem Local.free (h : Local P) :
    SheafOfModules.IsLocallyFree (sheaf P) ∧ SheafOfModules.IsFiniteType (sheaf P) := by
  choose T hT using h.cover
  let U := fun x => (T x).O
  let G (x : S.left) : (Frame.Local (sheaf P) (U x)).GeneratingSections :=
    { I := Fin (T x).r
      s := (Frame.Local (sheaf P) (U x)).freeHomEquiv (T x).trivial.hom
      epi := by rw [Equiv.symm_apply_apply]; infer_instance }
  let q : SheafOfModules.LocalGeneratorsData (sheaf P) :=
    { I := S.left
      X := U
      generators := G
      coversTop := by
        intro V x hx
        refine ⟨V ⊓ U x,homOfLE inf_le_left,?_,hx,hT x⟩
        exact (Sieve.mem_ofObjects_iff U _).mpr ⟨x,⟨homOfLE inf_le_right⟩⟩ }
  refine ⟨⟨q,⟨fun x => ?_⟩⟩,⟨q,⟨fun x => ?_⟩⟩⟩
  · have he : (G x).π = (T x).trivial.hom := Equiv.symm_apply_apply _ _
    change IsIso (G x).π
    rw [he]
    infer_instance
  · exact ⟨inferInstanceAs (Finite (Fin (T x).r))⟩

end gLocalFree

end
end SharpPeriods.GeometricGlue
