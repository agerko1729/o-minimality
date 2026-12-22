module

public import Speissegger.SphereCycles.Charts

@[expose] public section

/-!
# Exact strict cuts on the sphere

Choose one chart missing the reference path. Up to a positive
tolerance all competing arcs miss that pole. Both coordinate
change and distance measurement preserve the original tolerance.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.SphereCycles
open Sphere

set_option autoImplicit false

variable {A : Type} {M : Gauge} {V : A × Space → Space} {a : A} {P B : Set A}
  {γ : ℝ → Space} {n : Space} {d : ℝ}

def cut (M : Gauge) (V : A × Space → Space) (γ : ℝ → Space) (B : Set A) (δ : ℝ) (S : Set (A × Space)) :
    Set ((A × Pair) × ℝ) :=
  {w | w.1.1 ∈ B ∧ w.2 ∈ Ioo 0 δ ∧ ∃ T η, Segment (field V w.1.1) univ η 0 T ∧
    η 0 = w.1.2.1 ∧ η T = w.1.2.2 ∧ (∀ q ∈ Ioo 0 T, (w.1.1,η q) ∉ S) ∧ Close M γ η T w.2}

theorem cut_eq (ht : ∀ a ∈ B, Tangent (field V a)) (hn : n ∈ globe)
    (hv : MapsTo γ (Icc 0 1) (visible n)) (hm : ∀ η T e, e ≤ d → Close M γ η T e → pole n ∉ η '' Icc 0 T)
    (S : Set (A × Space)) :
    cut M V γ B d S = raiseArc n '' Frechet.cut (M.chart n hn) (single n V) (read n ∘ γ) B d (obstacle n S) := by
  refine Subset.antisymm ?_ ?_
  · rintro ⟨⟨a,x,y⟩,e⟩ ⟨ha,he,T,η,h,h₀,h₁,ho,hnear⟩
    have hp := hm _ _ _ he.2.le hnear
    have hs := segment_visible h hp
    have hh := read_segment hn (ht _ ha) h hp
    refine ⟨((a,read n (η 0),read n (η T)),e),⟨ha,he,T,_,hh,rfl,rfl,?_,hnear.read hn hv hs⟩,?_⟩
    · intro q hq
      change (a,paint n (read n (η q))) ∉ S
      rw [paint_read hn (hs (Ioo_subset_Icc_self hq))]
      exact ho q hq
    change ((a,paint n (read n (η 0)),paint n (read n (η T))),e) = ((a,x,y),e)
    rw [paint_read hn (hs (left_mem_Icc.mpr h.lt.le)),paint_read hn (hs (right_mem_Icc.mpr h.lt.le)),h₀,h₁]
  rintro _ ⟨⟨⟨a,x,y⟩,e⟩,⟨ha,he,T,η,h,h₀,h₁,ho,hnear⟩,rfl⟩
  exact ⟨ha,he,T,_,paint_segment (H := univ) hn (ht _ ha) h,congrArg _ h₀,congrArg _ h₁,ho,
    (close_paint hn hv).mpr hnear⟩

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

def LocalWithin (P : Set A) (M : Gauge) (V : A × Space → Space) (a : A) (γ : ℝ → Space) : Prop :=
  ∃ B ∈ 𝓝[P] a, B ⊆ P ∧ Definable sourceAtoms B ∧ ∃ δ > (0:ℝ),
    ∀ S, Definable sourceAtoms S →
      Definable sourceAtoms (cut M V γ B δ S) ∧
      Definable sourceAtoms {w ∈ cut M V γ B δ S | (w.1.1,w.1.2.2) ∈ S}

theorem within_of_chart (hp : Definable sourceAtoms P) (ht : ∀ a ∈ P, Tangent (field V a))
    (hM : M.Compatible) (hn : n ∈ globe) (hc : ContinuousOn γ (Icc 0 1)) (hv : MapsTo γ (Icc 0 1) (visible n))
    (hB : B ∈ 𝓝[P] a) (hb : Definable sourceAtoms B) (hd : 0 < d)
    (hcut : ∀ S, Definable sourceAtoms S →
      Definable sourceAtoms (Frechet.cut (M.chart n hn) (single n V) (read n ∘ γ) B d S)) :
    LocalWithin P M V a γ := by
  obtain ⟨r,hr,hmiss⟩ := pole_tolerance hM hn hc hv
  let e := min d r
  refine ⟨B ∩ P,inter_mem hB self_mem_nhdsWithin,inter_subset_right,hb.inter hp,e,lt_min hd hr,fun S hS => ?_⟩
  have hf : Definable sourceAtoms
      (Frechet.cut (M.chart n hn) (single n V) (read n ∘ γ) (B ∩ P) e (obstacle n S)) := by
    let p := DefMap.var (T := sourceAtoms) (X := (A × Plane × Plane) × ℝ)
    have h := (hcut _ (obstacle_named n hS)).inter ((p.fst.fst.test hp).inter (p.snd.less (DefMap.const r)))
    convert h using 1
    apply Set.ext
    intro z
    simp only [Frechet.cut,mem_ofPred_eq,mem_inter_iff,mem_Ioo,e,lt_min_iff,id_eq]
    tauto
  have he := cut_eq (B := B ∩ P) (d := e) (fun a ha => ht a ha.2) hn hv
    (fun _ _ _ h => hmiss _ _ _ (h.trans (min_le_right ..))) S
  have hd : Definable sourceAtoms (cut M V γ (B ∩ P) e S) := by
    rw [he]
    exact ((raiseArc_named n).restrict hf (subset_univ _)).image
  let w := DefMap.var (T := sourceAtoms) (X := (A × Pair) × ℝ)
  exact ⟨hd,hd.inter ((w.fst.fst.pair w.fst.snd.snd).test hS)⟩

end Speissegger.SphereCycles
