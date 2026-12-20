module

public import PeriodRelativeBettiNerve.Tame
public import PeriodSmoothDescent.Theorem

@[expose] public section

/-! # Simultaneous open neighborhoods for a finite simplicial decomposition -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleUnion
open unitInterval Cycles.Transport Cycles.Transport.Flags
open scoped Topology
variable {V : Type} [Fintype V] [PartialOrder V] {D E F : Set V} {x : Flags.Vector V}

theorem inside_inter : Flags.inside (E∩F) = Flags.inside E ∩ Flags.inside F := by
  apply Subset.antisymm (subset_inter (inside_mono inter_subset_left) (inside_mono inter_subset_right))
  rintro y ⟨he,hf⟩
  obtain ⟨i,hi,hi'⟩ := he.2.2
  obtain ⟨j,hj,hj'⟩ := hf.2.2
  exact ⟨he.1,he.2.1,i,⟨hi,hi'.unique hj' ▸ hj⟩,hi'⟩

theorem live (hx : x∈Flags.inside D) : 0 < mass E x ↔ ∃i∈E,0<x i := by
  rw [mass,Finset.sum_pos_iff_of_nonneg (fun i _ => keep_nonneg hx.1 E i)]
  constructor
  · rintro ⟨i,_,hi⟩
    by_cases h : i∈E
    · exact ⟨i,h,by simpa [keep,h] using hi⟩
    simp [keep,h] at hi
  rintro ⟨i,h,hi⟩
  exact ⟨i,Finset.mem_univ _,by simpa [keep,h] using hi⟩
theorem meet (hx : x∈Flags.inside D) (he : E⊆D) (hf : F⊆D) (le : Lower D E) (lf : Lower D F) :
    0 < mass (E∩F) x ↔ 0 < mass E x ∧ 0 < mass F x := by
  simp only [live hx]
  constructor
  · rintro ⟨i,⟨hi,hj⟩,hp⟩
    exact ⟨⟨i,hi,hp⟩,⟨i,hj,hp⟩⟩
  rintro ⟨⟨i,hi,hx'⟩,⟨j,hj,hy'⟩⟩
  rcases hx.2.1 i j hx'.ne' hy'.ne' with h|h
  · exact ⟨i,⟨hi,lf i (he hi) j hj h⟩,hx'⟩
  exact ⟨j,⟨le j (hf hj) i hi h,hj⟩,hy'⟩

variable {X : Type} [TopologicalSpace X] {U S T : Set X} (e : ↥U ≃ₜ ↥(Flags.inside D))
structure Codes (S : Set X) (E : Set V) : Prop where
  cells : E⊆D
  sub : S⊆U
  iff' : ∀x:U,(e x).val∈Flags.inside E ↔ x.val∈S
def wide (E : Set V) : Set X := {x | ∃ h : x∈U,0<mass E (e ⟨x,h⟩).val}
theorem wide_sub : wide e E ⊆ U := fun _ h => h.choose
theorem wide_iff (x : U) : x.val∈wide e E ↔ 0<mass E (e x).val :=
  ⟨fun h => h.choose_spec,fun h => ⟨x.prop,h⟩⟩
theorem wide_open : IsOpen ((Subtype.val : U → X) ⁻¹' wide e E) := by
  have h : (Subtype.val : U → X) ⁻¹' wide e E = {x|0<mass E (e x).val} :=
    Set.ext (wide_iff e)
  rw [h]
  exact isOpen_lt continuous_const ((mass_continuous E).comp (continuous_subtype_val.comp e.continuous))
namespace Codes
variable {e} (h : Codes e S E) (g : Codes e T F)
include h in
theorem subwide : S ⊆ wide e E := fun x hx => ⟨h.sub hx,mass_pos ((h.iff' ⟨x,h.sub hx⟩).mpr hx)⟩
include h g in
theorem inter : Codes e (S∩T) (E∩F) where
  cells := inter_subset_left.trans h.cells
  sub := inter_subset_left.trans h.sub
  iff' x := by rw [inside_inter,mem_inter_iff,mem_inter_iff,h.iff',g.iff']
include h in
theorem lower (hc : IsClosed ((Subtype.val : U → X) ⁻¹' S)) : Lower D E := by
  have he : IsClosed ((Subtype.val : Flags.inside D → Flags.Vector V) ⁻¹' Flags.inside E) := by
    have eq : (Subtype.val : Flags.inside D → Flags.Vector V) ⁻¹' Flags.inside E =
        e.symm ⁻¹' ((Subtype.val : U → X) ⁻¹' S) := by
      ext y
      simpa only [mem_preimage,Homeomorph.apply_symm_apply] using h.iff' (e.symm y)
    rw [eq];exact hc.preimage e.symm.continuous
  obtain ⟨Z,hZ,eq⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp he
  have both (y : Flags.inside D) : y.val∈Z ↔ y.val∈Flags.inside E := Set.ext_iff.mp eq y
  apply lower_of_closed
  have hs : Flags.inside E ⊆ Z := fun y hy => (both ⟨y,inside_mono h.cells hy⟩).mpr hy
  exact fun y hy => (both ⟨y,hy.2⟩).mp (closure_minimal hs hZ hy.1)
include h g in
theorem overlap (hs : IsClosed ((Subtype.val : U → X) ⁻¹' S))
    (ht : IsClosed ((Subtype.val : U → X) ⁻¹' T)) : wide e (E∩F)=wide e E ∩ wide e F := by
  ext y
  by_cases hy : y ∈ U
  · let x : U := ⟨y,hy⟩
    change x.val ∈ wide e _ ↔ x.val ∈ wide e E ∩ wide e F
    rw [mem_inter_iff,wide_iff,wide_iff,wide_iff,meet (e x).prop h.cells g.cells (h.lower hs) (g.lower ht)]
  exact iff_of_false (fun z => hy (wide_sub e z)) (fun z => hy (wide_sub e z.1))
end Codes
end SharpPeriods.AlgebraicBundleUnion


end

/-! ## Retraction within the simultaneous neighborhoods -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleUnion
open unitInterval Cycles.Transport Cycles.Transport.Flags
open scoped Topology
variable {V : Type} [Fintype V] [PartialOrder V] {D E : Set V}
variable {X : Type} [TopologicalSpace X] {U S : Set X} {e : ↥U ≃ₜ ↥(Flags.inside D)}
namespace Codes
variable (h : Codes e S E)
abbrev raw (x : wide e E) := (e ⟨x.val,wide_sub e x.prop⟩).val
theorem hr (x : wide e E) : raw x ∈ Flags.inside D := (e ⟨x.val,wide_sub e x.prop⟩).prop
theorem hm (x : wide e E) : 0 < mass E (raw x) := x.prop.choose_spec
theorem hc (x : wide e E) : retract E (raw x) ∈ Flags.inside E :=
  core_subset _ (Hyperdescent.core_retract (hr x) (hm x))
abbrev atTime (t : I) (x : wide e E) := mix t (raw x) (retract E (raw x))
include h in
theorem time (t : I) (x : wide e E) : atTime t x ∈ Flags.inside D := by
  by_cases ht : t=1
  · rw [atTime,ht,mix_one];exact inside_mono h.cells (hc x)
  exact Hyperdescent.keep_face (hr x) (hm x) t ht
include h in
theorem positive (t : I) (x : wide e E) : 0 < mass E (atTime t x) := by
  by_cases ht : t=1
  · rw [atTime,ht,mix_one];exact mass_pos (hc x)
  have hh : 0 < 1-t.val := sub_pos.mpr (lt_of_le_of_ne t.2.2 (fun z => ht (Subtype.ext z)))
  obtain ⟨i,hi,hp⟩ := (live (hr x)).mp (hm x)
  exact (live (h.time t x)).mpr ⟨i,hi,
    add_pos_of_pos_of_nonneg (mul_pos hh hp) (mul_nonneg t.2.1 ((hc x).1.1 i))⟩
def path (t : I) (x : wide e E) : U := e.symm ⟨_,h.time t x⟩
theorem path_eq (t : I) (x : wide e E) : (e (h.path t x)).val=atTime t x := by
  rw [path,Homeomorph.apply_symm_apply]
def slide (t : I) (x : wide e E) : wide e E :=
  ⟨(h.path t x).val,(wide_iff _ _).mpr (by rw [path_eq];exact h.positive t x)⟩
theorem start (x : wide e E) : h.slide 0 x = x := by
  have he : h.path 0 x = ⟨x.val,wide_sub e x.prop⟩ :=
    e.injective (Subtype.ext ((h.path_eq _ _).trans (mix_zero _ _)))
  exact Subtype.ext (congrArg (Subtype.val : U → X) he)
theorem finish (x : wide e E) : (h.slide 1 x).val∈S := by
  apply (h.iff' (h.path 1 x)).mp
  rw [path_eq,atTime,mix_one];exact hc x
theorem stay (t : I) (x : wide e E) (hx : x.val∈S) : (h.slide t x).val∈S := by
  apply (h.iff' (h.path t x)).mp
  rw [path_eq]
  by_cases ht : t=1
  · rw [atTime,ht,mix_one];exact hc x
  exact Hyperdescent.keep_face ((h.iff' _).mpr hx) (hm x) t ht

theorem continuous : Continuous (fun z : I × wide e E => h.slide z.1 z.2) := by
  have a : Continuous (fun x : wide e E => raw x) :=
    continuous_subtype_val.comp (e.continuous.comp (Cochains.inclusion (wide_sub e)).continuous)
  have b : Continuous fun x : wide e E => retract E (raw x) :=
    (((mass_continuous E).comp a).inv₀ fun x => (hm x).ne').smul ((keep_continuous E).comp a)
  have c : Continuous fun z : I × wide e E => atTime z.1 z.2 :=
    continuous_mix continuous_fst (a.comp continuous_snd) (b.comp continuous_snd)
  exact (continuous_subtype_val.comp (e.symm.continuous.comp (c.subtype_mk _))).subtype_mk _

def back : C(↥(wide e E),↥S) where
  toFun x := ⟨(h.slide 1 x).val,h.finish x⟩
  continuous_toFun := (continuous_subtype_val.comp (h.continuous.comp
    (continuous_const.prodMk continuous_id))).subtype_mk _
def equiv : ContinuousMap.HomotopyEquiv S (wide e E) where
  toFun := Cochains.inclusion h.subwide
  invFun := h.back
  left_inv := by
    let f := Cochains.inclusion h.subwide
    apply ContinuousMap.Homotopic.symm
    exact ⟨{ toFun := fun z => ⟨(h.slide z.1 (f z.2)).val,h.stay _ _ z.2.prop⟩
             continuous_toFun := (continuous_subtype_val.comp (h.continuous.comp
               (continuous_fst.prodMk (f.continuous.comp continuous_snd)))).subtype_mk _
             map_zero_left := fun x => Subtype.ext (congrArg (Subtype.val : wide e E → X) (h.start (f x)))
             map_one_left := fun _ => rfl }⟩
  right_inv := ContinuousMap.Homotopic.symm ⟨{
    toFun := fun z => h.slide z.1 z.2
    continuous_toFun := h.continuous
    map_zero_left := h.start
    map_one_left := fun _ => rfl }⟩
end Codes
end SharpPeriods.AlgebraicBundleUnion


end

/-! ## Label-preserving triangulation of semialgebraic closed covers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleUnion
open SharpLN.LN Cycles.Transport Cycles.Transport.Flags
open scoped Topology AffineRings
open Triangulating (Frame Low)
open Cycles.Size (Fits)
variable {X : Type} [TopologicalSpace X] {m : ℕ} {F : Frame X m} {U S T : Set X}

theorem labels (hu : Cochains.Describes F U) (hs : Cochains.Describes F S) (ht : Cochains.Describes F T)
    (hp : S⊆U) (hq : T⊆U) :
    ∃ (v : ℕ) (D E Z : Set (Face (Fin v))) (e : ↥U ≃ₜ ↥(Flags.inside D)),Codes e S E ∧ Codes e T Z := by
  let B := Bundle.mk (fun _ : RealSpace 0 => U) (fun _ => S)
  let N := 1 + m + hu.choose + hs.choose + ht.choose
  have low (W : Set X) (h : Cochains.Describes F W) (he : h.choose ≤ N) :
      Low N 0 (· ∈ F.incidence (fun _ : RealSpace 0 => W)) :=
    (Low.of_signs h.choose_spec (Fits.start he)).copy (Volumes.Copy.right 0 m)
  obtain ⟨_,_,hg⟩ := Triangulating.hardt (B := B) (P := fun _ : Fin 1 => fun _ => T)
    (Fits.start (show 0+m ≤ N by unfold N;omega)) (Fits.start (by simp;unfold N;omega))
    (low U hu (by unfold N;omega)) (low S hs (by unfold N;omega)) (fun _ => low T ht (by unfold N;omega))
  obtain ⟨L⟩ := hg {0} (singleton_nonempty _) (by rintro _ rfl _ rfl;exact fun _ _ => Iff.rfl)
  let Q := L.product
  let D := Q.parts B.locus
  let w : ↥(Flags.inside D) ≃ₜ ↥U := (onFaces D).trans (Q.fiber Q.point)
  have recode (W : Set X) (hi : W⊆U) (he : L.chart.Respects (F.image (fun _ => W))) :
      Codes w.symm W (Q.parts (fun _ => W)∩D) := by
    refine ⟨inter_subset_right,hi,fun x => ?_⟩
    obtain ⟨y,rfl⟩ := w.surjective x
    rw [Homeomorph.symm_apply_apply,inside_inter,mem_inter_iff,and_iff_left y.prop]
    exact (blend_mem_faces (inside_full y.prop)).symm.trans
      (Q.labels (fun _ => W) he (Q.point,onFaces D y))
  exact ⟨_,D,_,_,w.symm,recode S hp L.relative,recode T hq (L.preserves 0)⟩

theorem capture (h : Cochains.Describes F U) {W : Set X} (hi : W⊆U)
    (o : IsOpen ((Subtype.val : U → X) ⁻¹' W)) : Cochains.Captures F W := by
  obtain ⟨Y,hy,he⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp o
  have eq : W=U∩Y := by
    ext x
    constructor
    · intro hx;exact ⟨hi hx,(Set.ext_iff.mp he ⟨x,hi hx⟩).mpr hx⟩
    rintro ⟨hx,hz⟩;exact (Set.ext_iff.mp he ⟨x,hx⟩).mp hz
  rw [eq];exact h.relative hy

theorem Codes.bijective {V : Type} [Fintype V] [PartialOrder V] {D E : Set V}
    {e : ↥U ≃ₜ ↥(Flags.inside D)} (c : Codes e S E)
    (hu : Cochains.Describes F U) (hs : Cochains.Describes F S) :
    Bijective (Cochains.cut F.map c.subwide).h := by
  let b := capture hu (wide_sub (E:=E) e) (wide_open e)
  rw [← Cochains.induced_cut hs.captures b]
  exact Cochains.induced_bijective hs.captures b c.equiv

end SharpPeriods.AlgebraicBundleUnion


end

/-! ## Mayer–Vietoris for closed semialgebraic pieces -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleUnion
open AlgebraicBundleLine
section Cube
variable {A B C D A' B' C' D' : AlgebraicBundleLine.Complex ℂ 0}
    {f : Map A B} {g : Map C D} {p : Map A C} {q : Map B D}
    {f' : Map A' B'} {g' : Map C' D'} {p' : Map A' C'} {q' : Map B' D'}
    {a : Map A A'} {b : Map B B'} {c : Map C C'} {d : Map D D'}
theorem right (e : f.Commutes g p q) (hf : Bijective f.h) (hp : Bijective p.h)
    (hq : Bijective q.h) : Bijective g.h := by
  constructor
  · rintro x y he
    obtain ⟨x,rfl⟩ := hp.2 x
    obtain ⟨y,rfl⟩ := hp.2 y
    rw [← e.classes,← e.classes] at he
    exact congrArg p.h (hf.1 (hq.1 he))
  intro v
  obtain ⟨y,rfl⟩ := hq.2 v
  obtain ⟨z,rfl⟩ := hf.2 y
  exact ⟨p.h z,(e.classes z).symm⟩

theorem cube (s : Map.Commutes f g p q) (t : Map.Commutes f' g' p' q')
    (u : Map.Commutes f f' a b) (v : Map.Commutes g g' c d)
    (w : Map.Commutes p p' a c) (z : Map.Commutes q q' b d)
    (h : Bijective s.mv.h) (ha : Bijective a.h)
    (hb : Bijective b.h) (hc : Bijective c.h) (hd : Bijective d.h) : Bijective t.mv.h :=
  t.descent (right (show Map.Commutes s.cone t.cone u.cone v.cone from fun x => Prod.ext (w x.1) (z x.2))
    (s.excision h) (u.relative ha hb) (v.relative hc hd))
end Cube

open Cochains Triangulating
open scoped Topology
variable {X : Type} [TopologicalSpace X] {m : ℕ} (F : Frame X m) {U S T W : Set X}
theorem commutes (a : S⊆U) (b : W⊆T) (c : T⊆U) (d : W⊆S) :
    Map.Commutes (cut F.map a) (cut F.map b) (cut F.map c) (cut F.map d) := fun _ => rfl

theorem mayer (a : S⊆U) (b : W⊆T) (c : T⊆U) (d : W⊆S)
    (he : S∩T⊆W) (hc : U⊆S∪T) (hS : IsClosed ((Subtype.val : U → X) ⁻¹' S))
    (hT : IsClosed ((Subtype.val : U → X) ⁻¹' T))
    (hu : Describes F U) (hs : Describes F S) (ht : Describes F T) (hw : Describes F W) :
    Bijective (commutes F a b c d).mv.h := by
  have eq : W=S∩T := Subset.antisymm (subset_inter d b) he
  subst W
  obtain ⟨v,D,E,Z,e,g,f⟩ := labels hu hs ht a c
  let t := g.overlap f hS hT
  let i : wide e (E∩Z) ⊆ wide e E := t.subset.trans inter_subset_left
  let j : wide e (E∩Z) ⊆ wide e Z := t.subset.trans inter_subset_right
  let l := wide_sub (E:=E) e
  let r := wide_sub (E:=Z) e
  have htop : Bijective (commutes F l j r i).mv.h := Cochains.mayer_bijective F.map i j l r
    t.superset (hc.trans (union_subset_union g.subwide f.subwide)) (wide_open e) (wide_open e)
  exact cube (commutes F l j r i) (commutes F a b c d)
    (commutes F l a Subset.rfl g.subwide) (commutes F j b f.subwide (g.inter f).subwide)
    (commutes F r c Subset.rfl f.subwide) (commutes F i d g.subwide (g.inter f).subwide)
    htop (Map.bijective _ bijective_id) (g.bijective hu hs) (f.bijective hu ht) ((g.inter f).bijective hu hw)

end SharpPeriods.AlgebraicBundleUnion
