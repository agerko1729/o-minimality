module

public import Speissegger.Cycles.Count
public import Speissegger.Analytic.Language

@[expose] public section

/-! # One finite system of first returns for all periodic orbits -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
namespace Speissegger.Cycles
open Frechet

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {B : Set A} {O : Set Plane}

/-- Each section has a single-valued return. The marks of a fixed
point recover its entire periodic orbit. The selected fixed points
are in bijection with the isolated periodic orbits meeting the section. -/
def Reports (K : Sections V B O) :=
  ∀ i, DulacOmin.Named.Names Analytic.realLanguage (K.graph i) ∧
    DulacOmin.Named.Names Analytic.realLanguage (K.marks i) ∧
    DulacOmin.Named.Names Analytic.realLanguage (K.selected i) ∧
    (∀ a x y z, (a,x,y) ∈ K.graph i → (a,x,z) ∈ K.graph i → y = z) ∧
    (∀ a x, (a,x,x) ∈ K.graph i ↔ (a,x) ∈ K.W i ∧ (a,x,x) ∈ pairs V B O) ∧
    (∀ a x z, ((a,x,x),z) ∈ K.marks i ↔ (a,x) ∈ K.W i ∧ (a,x,z) ∈ pairs V B O) ∧
    ∀ a ∈ B, BijOn (K.observed i a) (sliceAt (K.selected i) a) (K.attended i a)

/-- The path and tolerance may vary. Taking the mark equal to the
initial point tests a full circuit. Taking the reference path
constant allows shrinking cycles around a singular point. -/
def LoopTests (V : A × Plane → Plane) (B : Set A) (O : Set Plane) :=
  ∀ (M : Gauge) (g : A → ℝ → Plane) (S : Set (A × Plane)), Reference B g → Definable sourceAtoms S →
    Definable sourceAtoms (loopArcs M V B O g S)

structure Detection (V : A × Plane → Plane) (B : Set A) (O : Set Plane) : Prop where
  periodic : Definable sourceAtoms (pairs V B O)
  isolated : Definable sourceAtoms (limits V B O)
  sections : ∃ K : Sections V B O, Reports K
  oriented : LoopTests V B O
  arc : ∀ (M : Gauge) (g : A → ℝ → Plane) (W H : Set (A × Plane)), Reference B g →
    Definable sourceAtoms W → Definable sourceAtoms H →
    W ⊆ B ×ˢ O → (∀ a ∈ B, sliceAt H a ⊆ O) → (∀ a ∈ B, IsPreconnected (sliceAt W a)) →
    (∀ a ∈ B, Disjoint (sliceAt H a) (sliceAt W a)) → Definable sourceAtoms (initial M V g W H)
  bound : ∃ N : ℕ, ∀ a ∈ B, (isolatedOrbits (field V a) O).encard ≤ N

theorem detection (h : Access V B O) (ho : IsOpen O) (hr : ∀ a ∈ B, Represents (field V a) O)
    (hu : ∀ a ∈ B, Unique (field V a) O) (K : Sections V B O) (ht : LoopTests V B O) :
    Detection V B O := by
  have hp : Definable sourceAtoms (pairs V B O) := by
    let c := fun _ : ℝ => (0:Plane)
    have hc : DefMap sourceAtoms I c := (DefMap.const (0:Plane)).restrict (def_interval DefMap.var) (subset_univ _)
    have hg := reference_const h.rules.base hc continuousOn_const
    convert (ht Gauge.standard _ ∅ hg .empty).ex using 1
    exact Set.ext fun ⟨_,_,_⟩ => pairs_iff hr _ hg.cont
  have hl := named_limits ho hu hp
  refine ⟨hp,hl,⟨K,fun i => ?_⟩,ht,fun M _ _ _ hg hw hh hs ht hc hd =>
    h.initial M hg hw hh hs ht hc hd,K.bound hr hu hl⟩
  exact ⟨DulacOmin.Named.names (K.named_graph i h),DulacOmin.Named.names (K.named_marks i h),
    DulacOmin.Named.names (K.named_selected i hl),fun _ _ _ _ => K.unique i h,
    fun _ _ => K.fixed i hr,fun _ _ _ => K.fixed_mark i hr,fun a _ => K.selected_bijective i hr hu a⟩

theorem polynomial_detection {d : ℕ} (hp : PolynomialFamily d V) (hv : DefMap sourceAtoms univ V) :
    Detection V univ univ := by
  have hX (a) : ContDiff ℝ 1 (field V a) :=
    contDiff_iff_contDiffAt.mpr fun z => (hp.analytic a z (mem_univ _)).contDiffAt
  obtain ⟨K⟩ := polynomial_sections hp hv
  exact detection (polynomial_access hp hv) isOpen_univ (fun a _ => represents_global (hX a))
    (fun a _ => unique_global (hX a).locallyLipschitz) K (fun _ _ _ hg hS => polynomial_loopArcs hp hv hg hS)

theorem analytic_detection (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1)) :
    Detection V B (Metric.ball 0 1) := by
  obtain ⟨⟨K⟩,hr⟩ := analytic_sections hB hb ha
  obtain ⟨M⟩ := Recovery.model_exists hB hb ha
  have hX (a) : ContDiff ℝ 1 (field M.G a) :=
    contDiff_iff_contDiffAt.mpr fun z => (M.analytic a z (mem_univ _)).contDiffAt
  exact detection (analytic_access hB hb ha) Metric.isOpen_ball hr
    (fun a ha => unique_model M.gt (M.eqn a ha) (hX a).locallyLipschitz) K
    (fun _ _ _ hg hS => analytic_loopArcs hB hb ha hg hS)

end Speissegger.Cycles
