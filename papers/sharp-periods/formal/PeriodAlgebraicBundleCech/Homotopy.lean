module

public import PeriodRelativeBettiLocal.Paths

@[expose] public section

/-! # Sliding into an endpoint fiber through local products of pairs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCech
namespace Move
open CategoryTheory Filter Cycles.Transport Variation.Paths unitInterval
open scoped Topology
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
    {a b : S} (B : Bundle S X) (γ : Path a b)

abbrev time := Retraction.time B γ
abbrev part : Set (B.along γ) := {z | z.val.2 ∈ B.boundary (γ z.val.1)}
variable {U : Set S} (P : Product B U)
def view (z : B.along γ) (h : γ (time B γ z) ∈ U) : B.total U :=
  ⟨(γ z.val.1,z.val.2),h,z.prop⟩
def move (z : B.along γ) (t : I) : B.along γ :=
  if h : γ (time B γ z) ∈ U ∧ γ t ∈ U then
    let y := P.iso _ h.2 (P.projection (view B γ z h.1))
    ⟨(t,y.val),y.prop⟩
  else z

variable (z : B.along γ) (t : I)
theorem preserves (hz : z∈part B γ) : move B γ P z t ∈ part B γ := by
  unfold move
  split
  · exact (P.preserves _ _ _).mp (P.projection_relative _ hz)
  exact hz
theorem moves (hz : γ (time B γ z) ∈ U) (ht : γ t∈U) : time B γ (move B γ P z t)=t := by
  unfold move
  rw [dite_eq_left ⟨hz,ht⟩]
  rfl
theorem sticks : move B γ P z (time B γ z)=z := by
  unfold move
  split
  · rename_i h
    let x : B.space (γ z.val.1) := ⟨z.val.2,z.prop⟩
    have e : P.projection (view B γ z h.1) = (P.iso _ h.1).symm x := P.inverse _ h.1 x
    exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val
      ((congrArg (P.iso _ h.1) e).trans ((P.iso _ h.1).apply_symm_apply x))))
  rfl

variable {Y : Type} [TopologicalSpace Y] (u : C(Y,B.along γ)) (v : C(Y,I))
theorem continuous_move (hP : P.Joint) (hu : ∀y, γ (time B γ (u y))∈U) (hv : ∀y, γ (v y)∈U) :
    Continuous (fun y => move B γ P (u y) (v y)) := by
  have he : Continuous (fun y => view B γ (u y) (hu y)) :=
    ((γ.continuous.comp ((Retraction.continuous_time B γ).comp u.continuous)).prodMk
      (continuous_subtype_val.snd.comp u.continuous)).subtype_mk _
  let w : Y → U := fun y => ⟨γ (v y),hv y⟩
  have hw : Continuous w := (γ.continuous.comp v.continuous).subtype_mk _
  have hr := v.continuous.prodMk (hP.comp (hw.prodMk (P.projection.continuous.comp he)))
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  refine hr.congr fun y => ?_
  change _ = (move B γ P (u y) (v y)).val
  rw [move,dite_eq_left ⟨hu y,hv y⟩]
  rfl

end Move
end SharpPeriods.AlgebraicBundleCech


end

/-! ## Continuously moving the position of a time cutoff -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCech
namespace Move
open CategoryTheory Filter Cycles.Transport Variation.Paths unitInterval
open scoped Topology
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
    {a b : S} (B : Bundle S X) (γ : Path a b)
variable {U : Set S} (P : Product B U) (f : C(B.along γ,B.along γ)) (s : I)
abbrev τ : C(I × B.along γ,I) :=
  ⟨fun x => time B γ (f x.2),(Retraction.continuous_time B γ).comp (f.continuous.comp continuous_snd)⟩
def ξ : C(I × B.along γ,I) :=
  ⟨fun x => min (τ B γ f x) (max s x.1),(τ B γ f).continuous.min (continuous_const.max continuous_fst)⟩
def slide (x : I × B.along γ) := move B γ P (f x.2) (ξ B γ f s x)

theorem small (x : I × B.along γ) (hx : τ B γ f x ≤ s) : slide B γ P f s x = f x.2 := by
  have e : ξ B γ f s x = time B γ (f x.2) := min_eq_left (hx.trans (le_max_left _ _))
  rw [slide,e,sticks]
theorem finish (z : B.along γ) : slide B γ P f s (1,z) = f z := by
  have ht : τ B γ f (1,z) ≤ (1 : I) := (τ B γ f (1,z)).prop.2
  have e : ξ B γ f s (1,z) = time B γ (f z) := min_eq_left (ht.trans (le_max_right _ _))
  rw [slide,e,sticks]
variable {t : I} (h : Icc s t ⊆ γ ⁻¹' U) (ht : ∀z, time B γ (f z) ≤ t)
include h ht
theorem start (z : B.along γ) : time B γ (slide B γ P f s (0,z)) ≤ s := by
  rcases le_total (time B γ (f z)) s with he|he
  · rw [small _ _ _ _ _ _ he]
    exact he
  have e : ξ B γ f s (0,z) = s := by
    change min _ (max s 0) = s
    rw [max_eq_left (show (0:I)≤s from s.prop.1)]
    exact min_eq_right he
  rw [slide,e,moves B γ P _ _ (h ⟨he,ht z⟩) (h ⟨le_rfl,he.trans (ht z)⟩)]

theorem continuous_slide (hP : P.Joint) : Continuous (slide B γ P f s) := by
  let v := τ B γ f
  let L := v ⁻¹' Iic s
  let R := v ⁻¹' Ici s
  have hc : ContinuousOn (slide B γ P f s) L :=
    (f.continuous.comp continuous_snd).continuousOn.congr (fun _ hx => small _ _ _ _ _ _ hx)
  have hd : ContinuousOn (slide B γ P f s) R := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let u : C(↥R,B.along γ) := ⟨fun x => f x.val.2,f.continuous.comp continuous_subtype_val.snd⟩
    let w : C(↥R,I) := ⟨fun x => ξ B γ f s x.val,(ξ B γ f s).continuous.comp continuous_subtype_val⟩
    exact continuous_move B γ P u w hP (fun x => h ⟨x.2,ht _⟩)
      (fun x => h ⟨le_min x.2 (le_max_left _ _),(min_le_left _ _).trans (ht _)⟩)
  have e := hc.union_of_isClosed hd (isClosed_Iic.preimage v.continuous) (isClosed_Ici.preimage v.continuous)
  exact continuousOn_univ.mp (e.mono (fun x _ => le_total (v x) s))
end Move
end SharpPeriods.AlgebraicBundleCech


end

/-! ## Endpoint surjectivity without compactness of the fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCech
namespace Move
open CategoryTheory Filter Cycles.Transport Variation.Paths unitInterval
open scoped Topology
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
    {a b : S} (B : Bundle S X) (γ : Path a b)
def Past (s : I) :=
  ∃ (f : C(B.along γ,B.along γ)) (hf : MapsTo f (part B γ) (part B γ)),
    (∀z,time B γ (f z)≤s) ∧ ∀k,(singular k).map (ofMap f hf)=𝟙 _

theorem terminal : Past B γ 1 := by
  refine ⟨ContinuousMap.id _,fun _ hz => hz,fun z => z.1.1.prop.2,fun k => ?_⟩
  change (singular k).map (𝟙 (B.pull γ))=𝟙 _
  exact (singular k).map_id _
theorem step {s t : I} {U : Set S} (P : Product B U) (hP : P.Joint)
    (h : Icc s t ⊆ γ ⁻¹' U) (ht : Past B γ t) : Past B γ s := by
  obtain ⟨f,hf,ht,he⟩ := ht
  let u : C(I × B.along γ,B.along γ) := ⟨_,continuous_slide B γ P f s h ht hP⟩
  let g : C(B.along γ,B.along γ) := ⟨fun z => u (0,z),u.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hu (i : I) (z : B.along γ) (hz : z ∈ part B γ) : u (i,z)∈part B γ :=
    preserves B γ P _ _ (hf hz)
  have hg : MapsTo g (part B γ) (part B γ) := fun z hz => hu 0 z hz
  refine ⟨g,hg,start B γ P f s h ht,fun k => ?_⟩
  exact (relative_homotopy k u hu _ _ (fun _ => rfl) (finish B γ P f s)).trans (he k)

theorem initial (h : Retraction.LocalProducts B γ) : Past B γ 0 := by
  by_contra hi
  apply (propagate (fun i => ¬ Past B γ i) ?_ hi) (terminal B γ)
  intro i
  obtain ⟨U,P,hP,hu⟩ := h i
  refine ⟨_,hu,fun s t e hs ht => hs (step B γ P hP ?_ ht)⟩
  let δ := e.somePath
  exact ((isPreconnected_range δ.continuous).Icc_subset ⟨0,δ.source⟩ ⟨1,δ.target⟩).trans
    (range_subset_iff.mpr e.somePath_mem)

def Covers (k) := Surjective ((singular k).map (B.includeAt γ 0 rfl))
theorem covers (h : Retraction.LocalProducts B γ) (k : ℕ) : Covers B γ k := by
  obtain ⟨f,hf,ht,he⟩ := initial B γ h
  have e (z) : (f z).val.1=0 := le_antisymm (ht z) (f z).val.1.prop.1
  have hp (z) : (f z).val.2 ∈ B.locus (γ 0) := by rw [← e z];exact (f z).prop
  let g : C(B.along γ,B.space (γ 0)) :=
    ⟨fun z => ⟨(f z).val.2,hp z⟩,
      (continuous_subtype_val.snd.comp f.continuous).subtype_mk _⟩
  let u : B.pull γ ⟶ B.fiber (γ 0) := ofMap g fun z hz => by
    change (f z).val.2∈B.boundary (γ 0)
    rw [← e z]
    exact hf hz
  have eq : u ≫ B.includeAt γ 0 rfl=ofMap f hf := by
    apply pair_ext
    ext z
    exact Subtype.ext (Prod.ext (e z).symm rfl)
  intro z
  refine ⟨(singular k).map u z,?_⟩
  change ((singular k).map u ≫ (singular k).map (B.includeAt γ 0 rfl)) z=z
  rw [← Functor.map_comp,eq,he]
  rfl

theorem stable (F : RelativeBetti.Family S X) (h : RelativeBetti.Local.Stable F) (k : ℕ) :
    Covers F.bundle γ k := by
  rcases h with h|h
  · exact covers _ _ (F.localProducts γ h) k
  exact ((ConcreteCategory.isIso_iff_bijective _).mp (RelativeBetti.Local.complex_iso k _ (h.paths γ 0 k))).2
end Move
end SharpPeriods.AlgebraicBundleCech
