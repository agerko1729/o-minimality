module

public import Speissegger.SphereCycles.Circuit
public import Speissegger.SphereCycles.Reference

@[expose] public section

/-!
# Exact positive arcs of a spherical period

An arbitrary definable family of reference paths can be used, even
with singular endpoints. The obstacle applies to the whole period.
Its endpoints are exempt. The distance is tested on the positive
initial arc up to the marked point.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.SphereCycles
open Sphere

set_option autoImplicit false

variable {A : Type} {V : A × Space → Space} {B : Set A} {g : A → ℝ → Space}
  {M : Gauge} {S : Set (A × Space)} {a : A} {x n : Space} {e : ℝ}

def loopArcs (M : Gauge) (V : A × Space → Space) (B : Set A)
    (g : A → ℝ → Space) (S : Set (A × Space)) : Set ((A × Pair) × ℝ) :=
  {w | let a := w.1.1
       let x := w.1.2.1
       let z := w.1.2.2
       a ∈ B ∧ ∃ T η, Circuit (field V a) x η T ∧ (∀ t ∈ Ioo 0 T, (a,η t) ∉ S) ∧
         ∃ q ∈ Ioc 0 T, η q = z ∧ Close M (g a) η q w.2}

theorem loopArcs_diag : ((a,x,x),e) ∈ loopArcs M V B g S ↔ a ∈ B ∧ ∃ T η, Circuit (field V a) x η T ∧
    (∀ t ∈ Ioo 0 T, (a,η t) ∉ S) ∧ Close M (g a) η T e := by
  constructor
  · rintro ⟨ha,T,η,h,hs,q,hq,he,hc⟩
    rcases hq.2.eq_or_lt with rfl | hl
    · exact ⟨ha,_,η,h,hs,hc⟩
    exact (h.seg.inside q ⟨hq.1,hl⟩ he).elim
  rintro ⟨ha,T,η,h,hs,hc⟩
  exact ⟨ha,T,η,h,hs,T,⟨h.seg.lt,le_rfl⟩,h.stop,hc⟩

abbrev restricted (B : Set A) (V : A × Space → Space) (n : Space) :=
  fun w : A × Plane => projected B V ((w.1,n),w.2)

def chartArcs (M : Gauge) (V : A × Space → Space) (B : Set A)
    (g : A → ℝ → Space) (S : Set (A × Space)) (n : Space) (hn : n ∈ globe) :=
  raiseArc n '' Cycles.loopArcs (M.chart n hn) (restricted B V n) (domain B g n) univ
    (fun a => read n ∘ g a) (obstacle n S)

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

namespace System
variable (h : System V B) (hg : Reference B g)
include h hg

theorem chartArcs_named (hn : n ∈ globe) (hS : Definable sourceAtoms S) :
    Definable sourceAtoms (chartArcs M V B g S n hn) := by
  have hv : Cycles.Global (restricted B V n) := h.charts.pullback (DefMap.var.pair (DefMap.const n))
  have hr := hv.loops (hg.known h.base n) .full (M.chart n hn) _ _
    (hg.in_chart h.base hn) (obstacle_named n hS)
  exact ((raiseArc_named n).restrict hr (subset_univ _)).image

theorem chartArcs_sound (hn : n ∈ globe) : chartArcs M V B g S n hn ⊆ loopArcs M V B g S := by
  rintro _ ⟨⟨⟨a,x,z⟩,e⟩,hm,rfl⟩
  obtain ⟨ha,T,η,ht,ho,q,hq,he,hc⟩ := Cycles.loopArcs_iff.mp hm
  have hv : Frechet.field (restricted B V n) a = chartField n (field V a) := System.eq ha.1 hn
  rw [hv] at ht
  exact ⟨ha.1,T,paint n ∘ η,paint_circuit (h.tangent a ha.1) hn ht,ho,q,hq,
    congrArg (paint n) he,(close_paint hn (hg.visible ha)).mpr hc⟩

theorem chartArcs_complete {η : ℝ → Space} {q T : ℝ} (ha : a ∈ domain B g n) (hn : n ∈ globe)
    (ht : Circuit (field V a) x η T) (ho : ∀ t ∈ Ioo 0 T, (a,η t) ∉ S)
    (hq : q ∈ Ioc 0 T) (hc : Close M (g a) η q e) (hp : pole n ∉ η '' Icc 0 T) :
    ((a,x,η q),e) ∈ chartArcs M V B g S n hn := by
  have hs := segment_visible ht.seg hp
  have hv : Frechet.field (restricted B V n) a = chartField n (field V a) := System.eq ha.1 hn
  have hm := ht.read (h.tangent a ha.1) hn hp
  rw [← hv] at hm
  refine ⟨((a,read n x,read n (η q)),e),Cycles.loopArcs_iff.mpr ⟨ha,T,_,hm,?_,q,hq,rfl,
    hc.read hn (hg.visible ha) (fun _ hz => hs (Icc_subset_Icc_right hq.2 hz))⟩,?_⟩
  · intro t hh
    change (a,paint n (read n (η t))) ∉ S
    rw [paint_read hn (hs (Ioo_subset_Icc_self hh))]
    exact ho _ hh
  have hx : x ∈ visible n := ht.start ▸ hs (left_mem_Icc.mpr ht.seg.lt.le)
  simp only [raiseArc,paint_read hn hx,paint_read hn (hs (Ioc_subset_Icc_self hq))]

theorem oriented (hS : Definable sourceAtoms S) : Definable sourceAtoms (loopArcs M V B g S) := by
  obtain ⟨F,hF,hf⟩ := hg.frames h
  let K := fun n : ↥F => chartArcs M V B g S n.val (hF n.property)
  have he : loopArcs M V B g S = ⋃ n, K n := by
    refine Subset.antisymm ?_ (iUnion_subset fun n => h.chartArcs_sound hg (hF n.property))
    rintro ⟨⟨a,x,z⟩,e⟩ ⟨ha,T,η,ht,ho,q,hq,he,hc⟩
    obtain ⟨n,hn,hp,hm⟩ := hf a ha _ ht.orbit
    change η q = z at he
    subst z
    exact mem_iUnion_of_mem (⟨n,hn⟩ : ↥F) (h.chartArcs_complete hg hm (hF hn) ht ho hq hc hp)
  rw [he]
  exact .finite_iUnion fun n => h.chartArcs_named hg (hF n.property) hS

end System
end Speissegger.SphereCycles
