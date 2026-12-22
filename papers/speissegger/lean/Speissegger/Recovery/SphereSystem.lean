module

public import Speissegger.Recovery.SphereProjected
public import Speissegger.Recovery.SphereSegment

@[expose] public section

/-! # Projected analytic families with moving poles -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin
open Speissegger.Recovery

namespace Speissegger.Sphere

set_option autoImplicit false

variable {A : Type} {B : Set A} {V : A × Space → Space} {n : Space}

def fixed (B : Set A) (V : A × Space → Space) := raw ((B ×ˢ globe).indicator V)
def moving (V : A × Space → Space) (w : (A × Space) × Space) :=
  reflect w.1.2 (V (w.1.1,reflect w.1.2 w.2))
def projected (B : Set A) (V : A × Space → Space) := fixed (B ×ˢ globe) (moving V)

theorem fixed_describes (B : Set A) (V : A × Space → Space) : Describes B V (fixed B V) := by
  constructor
  · intro a ha z
    have h : (a,embed z) ∈ B ×ˢ globe := ⟨ha,embed_mem z⟩
    simp only [fixed,raw,indicator_of_mem h]
  intro a ha z
  have h : (a,embed z) ∉ B ×ˢ globe := fun hk => ha hk.1
  simp [fixed,raw,indicator_of_notMem h,velocity]

theorem projected_eq {m : A} (hm : m ∈ B) (hn : n ∈ globe) :
    (fun z => projected B V ((m,n),z)) = chartField n (fun z => V (m,z)) := by
  funext z
  exact (fixed_describes (B ×ˢ globe) (moving V)).1 (m,n) ⟨hm,hn⟩ z

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem moving_analytic (ha : AnalyticOnNhd ℝ V (B ×ˢ globe)) :
    AnalyticOnNhd ℝ (moving V) ((B ×ˢ globe) ×ˢ globe) := by
  intro w hw
  let f := fun z : (A × Space) × Space => (z.1.1,reflect z.1.2 z.2)
  have h₁ : AnalyticAt ℝ (fun z : (A × Space) × Space => z.1.2) w := analyticAt_snd.comp analyticAt_fst
  have hf : AnalyticAt ℝ f w := (analyticAt_fst.comp analyticAt_fst).prod (analytic_reflect h₁ analyticAt_snd)
  exact analytic_reflect h₁ ((ha (f w) ⟨hw.1.1,reflect_mem hw.1.2 hw.2⟩).comp hf)

theorem projected_analytic (ha : AnalyticOnNhd ℝ V (B ×ˢ globe)) :
    ∀ m, AnalyticOnNhd ℝ (fun z => projected B V (m,z)) univ :=
  analytic_phase (moving_analytic ha) (fixed_describes _ _)

variable [FiniteDimensional ℝ A] {L : Set Atom}

theorem surface_definable (hb : Definable L B) : Definable L (B ×ˢ globe) := by
  let p := DefMap.var (T := L) (X := A × Space)
  exact (p.fst.test hb).inter (p.snd.test globe_definable)

theorem fixed_definable (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ globe)) : DefMap sourceAtoms univ (fixed B V) := by
  have hv := restricted_analytic (hB.prod globe_compact) (surface_definable hb) ha
  let q := DefMap.var (T := sourceAtoms) (X := A × Plane)
  exact velocity_definable q.snd ((q.fst.pair (embed_definable q.snd)).map hv)

theorem projected_definable (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ globe)) : DefMap sourceAtoms univ (projected B V) :=
  fixed_definable (hB.prod globe_compact) (surface_definable hb) (moving_analytic ha)

theorem projected_passage (hc : CompactCoverage (B ×ˢ globe)) (hB : IsCompact B)
    (hb : Definable sourceAtoms B) (ha : AnalyticOnNhd ℝ V (B ×ˢ globe)) :
    MonotoneFamily sourceAtoms (projected B V) :=
  projected_mono hc (hB.prod globe_compact) (surface_definable hb) (moving_analytic ha)
    (fixed_describes _ _)

end Speissegger.Sphere
