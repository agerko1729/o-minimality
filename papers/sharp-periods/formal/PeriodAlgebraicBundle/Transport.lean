module

public import PeriodAlgebraicBundle.Local
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-! # Topology on the space of horizontal germs -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle
open SharpLN.LN AlgebraicGeometry
open scoped Schemes AlgebraicGeometry

variable {X : Schemes.Space} {M : X.left.Modules}

/-- The étalé space of horizontal dual germs. Its fibers have the
discrete topology. -/
structure Total (F : Connection M) where
  base : Schemes.Point X
  elt : Dual M base

namespace Total
variable {F : Connection M}

def map (g : DualSection M) (x : Schemes.Point X) : Total F := ⟨x,g x⟩

instance : TopologicalSpace (Total F) where
  IsOpen T := ∀ O, IsOpen O → ∀ g : DualSection M, Horizontal F O g → IsOpen (O ∩ map g ⁻¹' T)
  isOpen_univ O h _ _ := by simpa using h
  isOpen_inter _ _ h k O ho g hg := by
    simpa only [preimage_inter,inter_inter_inter_comm,inter_self] using (h O ho g hg).inter (k O ho g hg)
  isOpen_sUnion T h O ho g hg := by
    rw [sUnion_eq_iUnion,preimage_iUnion,inter_iUnion]
    exact isOpen_iUnion fun t => h t.val t.property O ho g hg

theorem continuous_base : Continuous (base (F := F)) :=
  continuous_def.mpr fun _ h _ ho _ _ => ho.inter h

theorem cont {g : DualSection M} {O : Set (Schemes.Point X)} (ho : IsOpen O)
    (hg : Horizontal F O g) {p : Schemes.Point X} (hx : p ∈ O) : ContinuousAt (map (F := F) g) p :=
  continuousAt_def.mpr fun _ h => by
    obtain ⟨T,ht,hT,hx'⟩ := mem_nhds_iff.mp h
    exact mem_of_superset ((hT O ho g hg).mem_nhds ⟨hx,hx'⟩) (fun _ hy => ht hy.2)

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem image {g : DualSection M} {O : Set (Schemes.Point X)} (ho : IsOpen O)
    (hg : Horizontal F O g) : IsOpen (map (F := F) g '' O) := by
  intro V hv u hu
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,y,hy,e⟩
  have f : y = x := congrArg base e
  subst y
  have he : g x = u x := eq_of_heq (Total.mk.inj e).2
  filter_upwards [ho.mem_nhds hy,hv.mem_nhds hx,unique F x (ho.mem_nhds hy) (hv.mem_nhds hx) hg hu he] with z h₁ h₂ hz
  exact ⟨h₂,z,h₁,congrArg (Total.mk z) hz⟩

end Total

end SharpPeriods.AlgebraicBundle


end

/-! ## The sheaf of horizontal duals is a local system -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle
open SharpLN.LN AlgebraicGeometry
open scoped Schemes AlgebraicGeometry

variable {X : Schemes.Space} {M : X.left.Modules}

variable {F : Connection M} (D : Local F)
namespace Local

structure Label where
  c : Space D.r

instance : TopologicalSpace D.Label := ⊥
instance : DiscreteTopology D.Label := ⟨rfl⟩

abbrev piece := Total.base (F := F) ⁻¹' D.O
def project (x : D.piece) : D.O := ⟨x.val.base,x.2⟩
def label (x : D.piece) : D.Label := ⟨(D.basis _ x.2).symm x.val.elt⟩
def lift (x : D.O) (i : D.Label) : D.piece := ⟨Total.map (D.family i.c) x.val,x.2⟩

theorem lift_eq (x : D.piece) : D.lift (D.project x) (D.label x) = x := by
  rcases x with ⟨⟨p,a⟩,hp⟩
  apply Subtype.ext
  change Total.mk p (D.family ((D.basis p hp).symm a) p) = Total.mk p a
  rw [← D.eqn p hp,LinearEquiv.apply_symm_apply]

theorem label_lift (x : D.O) (i : D.Label) : D.label (D.lift x i) = i := by
  rcases i with ⟨c⟩
  change Label.mk ((D.basis x.val x.2).symm (D.family c x.val)) = Label.mk c
  rw [← D.eqn x.val x.2,LinearEquiv.symm_apply_apply]

theorem continuous_lift (i : D.Label) : Continuous (fun x : D.O => D.lift x i) := by
  apply Continuous.subtype_mk
  exact continuous_iff_continuousAt.mpr fun x =>
    (Total.cont D.opened (D.flat i.c) x.property).comp continuous_subtype_val.continuousAt

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem continuous_label : Continuous D.label := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let i := D.label x
  have hx : x.val ∈ Total.map (D.family i.c) '' D.O :=
    ⟨x.val.base,x.2,congrArg Subtype.val (D.lift_eq x)⟩
  apply (continuousAt_const (y := i)).congr
  filter_upwards [continuous_subtype_val.continuousAt ((Total.image D.opened (D.flat i.c)).mem_nhds hx)] with y hy
  obtain ⟨z,hz,e⟩ := hy
  have he : D.lift ⟨z,hz⟩ i = y := Subtype.ext e
  rw [← he,label_lift]

def trivialization : D.piece ≃ₜ D.O × D.Label where
  toFun x := (D.project x,D.label x)
  invFun z := D.lift z.1 z.2
  left_inv := D.lift_eq
  right_inv z := Prod.ext rfl (D.label_lift z.1 z.2)
  continuous_toFun := ((Total.continuous_base.comp continuous_subtype_val).subtype_mk _).prodMk D.continuous_label
  continuous_invFun := continuous_prod_of_discrete_right.mpr D.continuous_lift

end Local

variable (F) [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem covering : IsCoveringMap (Total.base (F := F)) := by
  intro x
  obtain ⟨D,hx,_⟩ := solutions F x univ_mem
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := D.Label)
  exact ⟨inferInstance,D.O,hx,D.opened,D.opened.preimage Total.continuous_base,D.trivialization,fun _ => rfl⟩

end SharpPeriods.AlgebraicBundle


end

/-! ## Continuation and uniqueness along arbitrary paths -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle
open SharpLN.LN AlgebraicGeometry
open scoped Schemes AlgebraicGeometry

variable {X : Schemes.Space} {M : X.left.Modules}
variable {F : Connection M} [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

variable {Y : Type} [TopologicalSpace Y] (γ : Y → Schemes.Point X) (w : ∀ y, Dual M (γ y))

def lift : Y → Total F := fun y => ⟨γ y,w y⟩

theorem along_iff : Along F γ w ∧ Continuous γ ↔ Continuous (lift (F := F) γ w) := by
  constructor
  · rintro ⟨h,hc⟩
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨U,hu,hx,g,hg,e⟩ := h y
    refine ((Total.cont hu hg hx).comp hc.continuousAt).congr ?_
    exact e.mono fun z hz => congrArg (Total.mk (γ z)) hz.symm
  intro h
  refine ⟨fun y => ?_,Total.continuous_base.comp h⟩
  obtain ⟨D,hd,_⟩ := solutions F (γ y) univ_mem
  let c := (D.basis _ hd).symm (w y)
  let g := D.family c
  have hx : lift (F := F) γ w y ∈ Total.map g '' D.O :=
    ⟨_,hd,congrArg (Total.mk (γ y)) ((D.eqn _ hd c).symm.trans ((D.basis _ hd).apply_symm_apply _))⟩
  refine ⟨D.O,D.opened,hd,g,D.flat c,?_⟩
  filter_upwards [h.continuousAt ((Total.image D.opened (D.flat c)).mem_nhds hx)] with z hz
  obtain ⟨p,_,e⟩ := hz
  have he : p = γ z := congrArg Total.base e
  subst p
  exact eq_of_heq (Total.mk.inj e.symm).2

theorem unique_along [PreconnectedSpace Y] {u : ∀ y, Dual M (γ y)} (hγ : Continuous γ)
    (h : Along F γ w) (hu : Along F γ u) {t : Y} (he : w t = u t) : w = u := by
  have e : lift (F := F) γ w = lift (F := F) γ u :=
    (covering F).eq_of_comp_eq ((along_iff ..).mp ⟨h,hγ⟩) ((along_iff ..).mp ⟨hu,hγ⟩) rfl t
      (congrArg (Total.mk (γ t)) he)
  exact funext fun y => eq_of_heq (Total.mk.inj (congrFun e y)).2

theorem continuation (F : Connection M) (γ : unitInterval → Schemes.Point X) (hγ : Continuous γ) (a : Dual M (γ 0)) :
    ∃! w : ∀ t, Dual M (γ t), Along F γ w ∧ w 0 = a := by
  obtain ⟨δ,h,hx⟩ := (covering F).exists_path_lifts ⟨γ,hγ⟩ ⟨_,a⟩ rfl
  have he (t) : ∃ c, Total.mk (γ t) c = δ t := by
    rw [← show (δ t).base = γ t from congrFun h t]
    exact ⟨(δ t).elt,rfl⟩
  choose w hw using he
  have e : lift γ w = δ := funext hw
  have h' := ((along_iff ..).mpr (e.symm ▸ δ.continuous)).1
  have h₀ := eq_of_heq (Total.mk.inj ((hw 0).trans hx)).2
  exact ⟨w,⟨h',h₀⟩,fun y hy => unique_along γ y hγ hy.1 h' (hy.2.trans h₀.symm)⟩

end SharpPeriods.AlgebraicBundle


end

/-! ## Linearity of local transport -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle
open SharpLN.LN AlgebraicGeometry
open scoped Schemes AlgebraicGeometry

variable {X : Schemes.Space} {M : X.left.Modules}
variable {F : Connection M} [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

variable {Y : Type} [TopologicalSpace Y] {γ : Y → Schemes.Point X} {w u : ∀ y, Dual M (γ y)}

theorem Along.local_eq (h : Along F γ w) (hc : Continuous γ) (t : Y) (D : Local F) (hx : γ t ∈ D.O) :
    ∃ c, ∀ᶠ y in 𝓝 t, w y = D.family c (γ y) := by
  let c := (D.basis _ hx).symm (w t)
  obtain ⟨O,ho,hp,g,hg,he⟩ := h t
  have ee : g (γ t) = D.family c (γ t) :=
    he.self_of_nhds.symm.trans (((D.basis _ hx).apply_symm_apply _).symm.trans (D.eqn _ hx c))
  refine ⟨c,?_⟩
  have hh := unique F (γ t) (ho.mem_nhds hp) (D.opened.mem_nhds hx) hg (D.flat c) ee
  filter_upwards [he,hc.continuousAt.eventually hh] with y h₁ h₂
  exact h₁.trans h₂

theorem Along.add (h : Along F γ w) (h' : Along F γ u) (hc : Continuous γ) :
    Along F γ (fun t => w t + u t) := by
  intro t
  obtain ⟨D,hx,_⟩ := solutions F (γ t) univ_mem
  obtain ⟨a,ha⟩ := h.local_eq hc t D hx
  obtain ⟨b,hb⟩ := h'.local_eq hc t D hx
  refine ⟨D.O,D.opened,hx,D.family (a+b),D.flat _,?_⟩
  filter_upwards [ha,hb,hc.continuousAt (D.opened.mem_nhds hx)] with y h₁ h₂ hy
  simp only [h₁,h₂,← D.eqn _ hy,map_add]

theorem Along.smul (h : Along F γ w) (hc : Continuous γ) (k : ℂ) :
    Along F γ (fun t => k • w t) := by
  intro t
  obtain ⟨D,hx,_⟩ := solutions F (γ t) univ_mem
  obtain ⟨a,ha⟩ := h.local_eq hc t D hx
  refine ⟨D.O,D.opened,hx,D.family (k • a),D.flat _,?_⟩
  filter_upwards [ha,hc.continuousAt (D.opened.mem_nhds hx)] with y h₁ hy
  simp only [h₁,← D.eqn _ hy,map_smul]

end SharpPeriods.AlgebraicBundle
