module

public import Speissegger.SphereCycles.Matching

@[expose] public section

/-! # Definable coordinates and the time-preserving field in a fixed chart -/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.SphereCycles
open Sphere

set_option autoImplicit false

variable {A : Type} {a : A} {n : Space} {γ : ℝ → Space} {S : Set (A × Space)} {V : A × Space → Space}

def single (n : Space) (V : A × Space → Space) := fun w : A × Plane => chartField n (field V w.1) w.2

def obstacle (n : Space) (S : Set (A × Space)) := {w : A × Plane | (w.1,paint n w.2) ∈ S}

def raiseArc (n : Space) (w : (A × Plane × Plane) × ℝ) : (A × Pair) × ℝ :=
  ((w.1.1,paint n w.1.2.1,paint n w.1.2.2),w.2)

theorem read_named (n : Space) : DefMap sourceAtoms univ (read n) := by
  let p := reflect_definable (DefMap.const n) (DefMap.var (T := sourceAtoms) (X := Space))
  let h := (DefMap.const (1:ℝ)).sub p.snd
  exact (Recovery.totalQuotient_definable p.fst.fst h).pair (Recovery.totalQuotient_definable p.fst.snd h)

theorem read_cont (hn : n ∈ globe) (hg : MapsTo γ (Icc 0 1) (visible n)) (hc : ContinuousOn γ (Icc 0 1)) :
    ContinuousOn (read n ∘ γ) (Icc 0 1) :=
  (show ContinuousOn (read n) (visible n) from fun _ hz =>
    (read_continuousAt hn hz).continuousWithinAt).comp hc hg

theorem curve_visible (hg : DefMap sourceAtoms (Icc 0 1) γ) (hs : MapsTo γ (Icc 0 1) globe) :
    ∃ n ∈ globe, MapsTo γ (Icc 0 1) (visible n) := by
  obtain ⟨n,hn,hp⟩ := (curve_thin source_tests hg).miss
  exact ⟨n,hn,fun t ht => ⟨hs ht,fun h => hp ⟨t,ht,h⟩⟩⟩

theorem segment_visible {X : Space → Space} {H : Set Space} {η : ℝ → Space} {s t : ℝ}
    (h : Segment X H η s t) (hp : pole n ∉ η '' Icc s t) : MapsTo η (Icc s t) (visible n) :=
  fun q hq => ⟨h.surface hq,fun hh => hp ⟨q,hq,hh⟩⟩

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem analytic_single (hn : n ∈ globe) {z : Space} (hz : z ∈ visible n)
    (h : AnalyticAt ℝ V (a,z)) : AnalyticAt ℝ (single n V) (a,read n z) := by
  let f := fun w : A × Plane => (w.1,paint n w.2)
  have hf : AnalyticAt ℝ f (a,read n z) :=
    analyticAt_fst.prod ((analytic_paint n _).comp_of_eq analyticAt_snd rfl)
  have hg := h.comp_of_eq hf (show f (a,read n z) = (a,z) from congrArg _ (paint_read hn hz))
  exact analytic_velocity analyticAt_snd (analytic_reflect analyticAt_const hg)

variable [FiniteDimensional ℝ A]

theorem obstacle_named (n : Space) (h : Definable sourceAtoms S) :
    Definable sourceAtoms (obstacle n S) := by
  let w := DefMap.var (T := sourceAtoms) (X := A × Plane)
  exact (w.fst.pair (paint_definable (DefMap.const n) w.snd)).test h

theorem raiseArc_named (n : Space) : DefMap sourceAtoms univ (raiseArc (A := A) n) := by
  let w := DefMap.var (T := sourceAtoms) (X := (A × Plane × Plane) × ℝ)
  exact (w.fst.fst.pair ((paint_definable (DefMap.const n) w.fst.snd.fst).pair
    (paint_definable (DefMap.const n) w.fst.snd.snd))).pair w.snd

end Speissegger.SphereCycles
