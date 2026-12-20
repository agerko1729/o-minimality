module

public import PeriodDeligneCompactification

@[expose] public section

/-! # A birational open chart cannot identify distinct points of a separated scheme -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLocalImmersion
open CategoryTheory AlgebraicGeometry Schemes Topology
open scoped Schemes AlgebraicGeometry
variable {X Y U:Space} [AlgebraicGeometry.IsIntegral X.left] [IsSeparated X.hom] (f:X⟶Y)
variable (i:U⟶X) [IsOpenImmersion i.left] [IsOpenImmersion (i.left≫f.left)]
theorem saturated (x:X.left) (y:U.left) (e:f.left x=(i.left≫f.left) y) : x=i.left y := by
  let k := i.left≫f.left
  let W := f.left ⁻¹ᵁ k.opensRange
  have hx : x∈W := ⟨y,e.symm⟩
  have : Nonempty W.toScheme := ⟨⟨x,hx⟩⟩
  let j := W.ι
  have b : range (j≫f.left)⊆range k := by
    rintro _ ⟨v,rfl⟩
    exact v.prop
  let t := IsOpenImmersion.lift k (j≫f.left) b
  have a : t≫k=j≫f.left := IsOpenImmersion.lift_fac ..
  have c : range i.left⊆range j := by
    rintro _ ⟨v,rfl⟩
    exact ⟨⟨i.left v,⟨v,rfl⟩⟩,rfl⟩
  let u := IsOpenImmersion.lift j i.left c
  have h : u≫j=i.left := IsOpenImmersion.lift_fac ..
  have : IsOpenImmersion u := inferInstance
  have : AlgebraicGeometry.IsIntegral W.toScheme := isIntegral_of_isOpenImmersion j
  have : IsDominant u := ⟨u.opensRange.isOpen.dense ⟨_,mem_range_self y⟩⟩
  have n : u≫t=𝟙 _ := (cancel_mono k).mp (by
    rw [Category.assoc,a,←Category.assoc,h,Category.id_comp])
  have r : t≫i.left=j := ext_of_isDominant_of_isSeparated X.hom (by
    rw [←f.w,←Category.assoc,Category.assoc t,show i.left≫f.left=k from rfl,a,Category.assoc])
    u (by rw [←Category.assoc,n,Category.id_comp,h])
  have w : t ⟨x,hx⟩=y := k.isOpenEmbedding.injective
    ((congrArg (fun q => q ⟨x,hx⟩) a).trans e)
  exact (congrArg (fun q => q ⟨x,hx⟩) r).symm.trans (congrArg (⇑i.left) w)
end SharpPeriods.DeligneLocalImmersion


end

/-! ## Global recognition of an open immersion from integral local charts -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLocalImmersion
open CategoryTheory AlgebraicGeometry Schemes Topology
open scoped Schemes AlgebraicGeometry
variable {X Y U:Space} [AlgebraicGeometry.IsIntegral X.left] [IsSeparated X.hom] (f:X⟶Y)
def Locally := ∀x:X.left,∃(U:Space) (i:U⟶X) (_:IsOpenImmersion i.left),
    IsOpenImmersion (i.left≫f.left) ∧ x∈range i.left

theorem immersion (h:Locally f) : IsOpenImmersion f.left := by
  have t : Injective f.left := by
    intro x y e
    obtain ⟨U,i,s,t,z,rfl⟩ := h y
    exact saturated f i x z e
  have o : IsOpenMap f.left := by
    intro V v
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨U,i,s,u,y,rfl⟩ := h x
    have p := (i.left≫f.left).isOpenEmbedding.isOpenMap _ (v.preimage i.left.continuous)
    refine Filter.mem_of_superset (p.mem_nhds ⟨y,hx,rfl⟩) ?_
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨i.left z,hz,rfl⟩
  have a : ∀x,IsIso (f.left.stalkMap x) := by
    intro x
    obtain ⟨U,i,s,u,y,rfl⟩ := h x
    have : IsIso (f.left.stalkMap (i.left y)≫i.left.stalkMap y) := by
      rw [←Scheme.Hom.stalkMap_comp]
      exact (IsOpenImmersion.iff_isIso_stalkMap.mp u).2 y
    exact IsIso.of_isIso_comp_right _ (i.left.stalkMap y)
  exact IsOpenImmersion.of_isIso_stalkMap _ (.of_continuous_injective_isOpenMap f.left.continuous t o)

structure Claims : Prop where
  glue : ∀(X Y:Space) [AlgebraicGeometry.IsIntegral X.left] [IsSeparated X.hom] (f:X⟶Y),
    Locally f → IsOpenImmersion f.left
theorem verified : Claims := ⟨@immersion⟩
end SharpPeriods.DeligneLocalImmersion
