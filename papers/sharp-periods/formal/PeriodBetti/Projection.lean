module

public import PeriodBetti.Path

@[expose] public section

/-! # Trivializing a pair successively over compact subintervals -/

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Classical Topology
namespace SharpPeriods.Variation.Paths.Retraction

open Cycles.Transport CategoryTheory unitInterval

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (B : Bundle S X)
    {a b : S} (γ : Path a b)

def time (z : B.along γ) : I := z.val.1

theorem continuous_time : Continuous (time B γ) :=
  continuous_fst.comp continuous_subtype_val

def insert (i : I) (x : B.space (γ i)) : B.along γ := ⟨(i,x.val),x.property⟩

/-- A continuous projection to the initial fiber inducing a
homeomorphism of pairs on each fiber over the segment. -/
def Trivial (A : Set I) (F : B.along γ → X) :=
  ContinuousOn F (time B γ ⁻¹' A) ∧ ∀ i ∈ A, ∃ e : B.space (γ i) ≃ₜ B.space (γ 0),
    (∀ x, F (insert B γ i x) = (e x).val) ∧
    ∀ x, x.val ∈ B.boundary (γ i) ↔ (e x).val ∈ B.boundary (γ 0)

theorem initial : ∃ F, Trivial B γ (Iic 0) F := by
  refine ⟨fun z => z.val.2,(continuous_snd.comp continuous_subtype_val).continuousOn,fun i hi => ?_⟩
  have he : i = 0 := le_antisymm hi i.property.1
  subst i
  exact ⟨Homeomorph.refl _,fun _ => rfl,fun _ => Iff.rfl⟩

variable {U : Set S} (P : Product B U) {s : I} (hs : γ s ∈ U)
   (e : B.space (γ s) ≃ₜ B.space (γ 0))

def slide (z : B.along γ) : X :=
  if h : γ z.val.1 ∈ U then (e (P.iso _ hs (P.projection ⟨(γ z.val.1,z.val.2),h,z.property⟩))).val
  else z.val.2

theorem slide_insert {i : I} (hi : γ i ∈ U) (x : B.space (γ i)) :
    slide B γ P hs e (insert B γ i x) = (e (P.iso _ hs ((P.iso _ hi).symm x))).val := by
  unfold slide insert
  rw [dite_eq_left hi,P.inverse]

theorem slide_continuous : ContinuousOn (slide B γ P hs e) (time B γ ⁻¹' (γ ⁻¹' U)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let L : ↥(time B γ ⁻¹' (γ ⁻¹' U)) → B.total U :=
    fun z => ⟨(γ z.val.val.1,z.val.val.2),z.property,z.val.property⟩
  have hL : Continuous L :=
    ((((γ.continuous.comp continuous_fst).prodMk continuous_snd).comp
       continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
  have hc : Continuous (fun z => (e (P.iso _ hs (P.projection (L z)))).val) :=
    continuous_subtype_val.comp (e.continuous.comp
      ((P.iso _ hs).continuous.comp (P.projection.continuous.comp hL)))
  apply hc.congr
  intro z
  change _ = slide B γ P hs e z.val
  rw [slide,dite_eq_left (show γ z.val.val.1 ∈ U from z.property)]

theorem slide_trivial
    (he : ∀ x, x.val ∈ B.boundary (γ s) ↔ (e x).val ∈ B.boundary (γ 0)) :
    Trivial B γ (γ ⁻¹' U) (slide B γ P hs e) := by
  refine ⟨slide_continuous B γ P hs e,fun i hi =>
    ⟨((P.iso _ hi).symm.trans (P.iso _ hs)).trans e,slide_insert B γ P hs e hi,fun x => ?_⟩⟩
  let y := (P.iso _ hi).symm x
  have hy : P.iso _ hi y = x := (P.iso _ hi).apply_symm_apply x
  exact ((hy ▸ P.preserves _ hi y).symm.trans (P.preserves _ hs y)).trans (he _)


end SharpPeriods.Variation.Paths.Retraction


end

/-! ## Pasting the local identifications through an interval -/

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Classical Topology
namespace SharpPeriods.Variation.Paths.Retraction

open Cycles.Transport CategoryTheory unitInterval

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (B : Bundle S X)
    {a b : S} (γ : Path a b)


theorem Trivial.restrict {A E : Set I} {F G : B.along γ → X} (h : Trivial B γ A F)
    (hE : E ⊆ A) (he : EqOn G F (time B γ ⁻¹' E)) : Trivial B γ E G := by
  refine ⟨(h.1.mono (preimage_mono hE)).congr he,fun i hi => ?_⟩
  obtain ⟨e,hf,hb⟩ := h.2 i (hE hi)
  exact ⟨e,fun x => (he (x := insert B γ i x) hi).trans (hf x),hb⟩

theorem Trivial.union {A E : Set I} {F : B.along γ → X} (hA : IsClosed A) (hE : IsClosed E)
    (h : Trivial B γ A F) (h' : Trivial B γ E F) : Trivial B γ (A ∪ E) F :=
  ⟨h.1.union_of_isClosed h'.1 (hA.preimage (continuous_time B γ)) (hE.preimage (continuous_time B γ)),
    fun i hi => hi.elim (h.2 i) (h'.2 i)⟩

def Past (t : I) := ∃ F, Trivial B γ (Iic t) F

theorem past {s t : I} {U : Set S} (P : Product B U) (hU : Icc s t ⊆ γ ⁻¹' U)
    (hp : Past B γ s) : Past B γ t := by
  obtain ⟨F,hF⟩ := hp
  rcases le_total t s with h|h
  · exact ⟨F, hF.restrict B γ (Iic_subset_Iic.mpr h) (fun _ _ => rfl)⟩
  have hs : γ s ∈ U := hU ⟨le_rfl,h⟩
  obtain ⟨e,he,hb⟩ := hF.2 s le_rfl
  let G := slide B γ P hs e
  let L (z : B.along γ) := if time B γ z ≤ s then F z else G z
  have hL : Trivial B γ (Iic s) L := hF.restrict B γ Subset.rfl (fun _ hz => ite_eq_left hz)
  have hk : Trivial B γ (Icc s t) L := by
    apply (slide_trivial B γ P hs e hb).restrict B γ hU
    rintro ⟨⟨i,x⟩,hi⟩ ⟨hl,hr⟩
    change s ≤ i at hl
    let y : B.space (γ i) := ⟨x,hi⟩
    change (if i ≤ s then F (insert B γ i y) else G (insert B γ i y)) = G (insert B γ i y)
    by_cases h' : i ≤ s
    · obtain rfl := le_antisymm h' hl
      dsimp only [G]
      rw [ite_eq_left le_rfl,he,slide_insert B γ P hs e hs,(P.iso _ hs).apply_symm_apply]
    · exact ite_eq_right h'
  refine ⟨L,(hL.union B γ isClosed_Iic isClosed_Icc hk).restrict B γ ?_ (fun _ _ => rfl)⟩
  intro i hi
  exact (le_total i s).imp id (fun hs => ⟨hs,hi⟩)

/-- A local product of pairs is needed only over neighborhoods
relative to the path. -/
def LocalProducts := ∀ i, ∃ (U : Set S) (P : Product B U), P.Joint ∧ γ ⁻¹' U ∈ 𝓝 i

theorem trivial (h : LocalProducts B γ) : ∃ F, Trivial B γ univ F := by
  have ht : Past B γ 1 := by
    apply propagate _ _ (initial B γ)
    intro i
    obtain ⟨U,P,_,hu⟩ := h i
    refine ⟨_,hu,fun s t hst hp => past B γ P ?_ hp⟩
    let δ := hst.somePath
    exact ((isPreconnected_range δ.continuous).Icc_subset ⟨0,δ.source⟩ ⟨1,δ.target⟩).trans
      (range_subset_iff.mpr hst.somePath_mem)
  obtain ⟨F,hF⟩ := ht
  exact ⟨F,hF.restrict B γ (fun i _ => i.property.2) (fun _ _ => rfl)⟩

end SharpPeriods.Variation.Paths.Retraction


end

/-! ## Faithfulness of transport along a locally trivial family of pairs -/

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Classical Topology
namespace SharpPeriods.Variation.Paths.Retraction

open Cycles.Transport CategoryTheory unitInterval

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (B : Bundle S X)
    {a b : S} (γ : Path a b)


variable {F : B.along γ → X} (hF : Trivial B γ univ F)

theorem Trivial.locus (hF : Trivial B γ univ F) (z : B.along γ) : F z ∈ B.locus (γ 0) := by
  obtain ⟨⟨i,x⟩,hx⟩ := z
  obtain ⟨e,he,_⟩ := hF.2 i (mem_univ _)
  exact (he ⟨x,hx⟩).symm ▸ (e ⟨x,hx⟩).property

theorem Trivial.boundary (hF : Trivial B γ univ F) (z : B.along γ)
    (hz : z.val.2 ∈ B.boundary (γ z.val.1)) : F z ∈ B.boundary (γ 0) := by
  obtain ⟨⟨i,x⟩,hx⟩ := z
  obtain ⟨e,he,hb⟩ := hF.2 i (mem_univ _)
  exact (he ⟨x,hx⟩).symm ▸ (hb ⟨x,hx⟩).mp hz

def projection : B.pull γ ⟶ B.fiber (γ 0) :=
  ofMap ⟨fun z => ⟨F z,hF.locus B γ z⟩,(continuousOn_univ.mp hF.1).subtype_mk _⟩
    (hF.boundary B γ)

theorem projection_comp (i : I) : ∃ e : B.fiber (γ i) ≅ B.fiber (γ 0),
    B.includeAt γ i rfl ≫ projection B γ hF = e.hom := by
  obtain ⟨e,he,hb⟩ := hF.2 i (mem_univ _)
  refine ⟨ofHomeomorph e hb,?_⟩
  apply pair_ext
  ext x
  exact Subtype.ext (he x)

theorem injective (h : LocalProducts B γ) (i : I) {u : S} (hi : γ i = u)
    (H : TopPair.{0} ⥤ ModuleCat.{0} ℂ) : Injective (H.map (B.includeAt γ i hi)) := by
  subst u
  obtain ⟨F,hF⟩ := trivial B γ h
  obtain ⟨e,he⟩ := projection_comp B γ hF i
  intro x y hxy
  have hh : H.map e.hom x = H.map e.hom y := by
    rw [← he,Functor.map_comp]
    exact congrArg (H.map (projection B γ hF)) hxy
  exact ((H.mapIso e).hom_inv_id_apply x).symm.trans
    ((congrArg (H.map e.inv) hh).trans ((H.mapIso e).hom_inv_id_apply y))

theorem unique (h : LocalProducts B γ) {k : ℕ} {x : (singular k).obj (B.fiber a)}
    {y z : (singular k).obj (B.fiber b)} (hy : B.Travels γ (singular k) x y)
    (hz : B.Travels γ (singular k) x z) : y = z :=
  injective B γ h 1 γ.target (singular k) (hy.symm.trans hz)


end SharpPeriods.Variation.Paths.Retraction
