module

public import Speissegger.Recovery.Match
public import Speissegger.Recovery.Model

@[expose] public section

/-!
# Monotone passage in a compact analytic family

The reduction here uses generic coverage of horizontally nontrivial
fibres. For the input field we require joint analyticity through the
closed square only. By a bounded analytic coordinate change it is
enough to establish coverage for fields with globally analytic phase
fibres. The physical field need not be definable off the input box.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior Hilbert16.Interior.Bridge
open DulacOmin

namespace Speissegger.Recovery

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {V : A × Plane → Plane} {K : Set (A × Plane)}
local notation "Lx" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation "Ly" => ContinuousLinearMap.snd ℝ ℝ ℝ

def CompactCoverage (B : Set A) : Prop :=
  ∀ (V : A × Plane → Plane) (h : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1)),
    (∀ a ∈ B, AnalyticOnNhd ℝ (fun z => V (a,z)) univ) →
    ∀ U : Scene.Generic (compactSystem B V h).Index, Scalar.covered (compactSystem B V h) U

def liftField {Q : Type} (p : Q → A) (V : A × Plane → Plane) (w : Q × Plane) := V (p w.1,w.2)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {p : Q → A} {D : Set (Q × Plane)}

theorem analytic_square_pull_x (hc : CompactCoverage B) (hB : IsCompact B)
    (hb : Definable sourceAtoms B) (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hp : DefMap sourceAtoms univ p) (hk : Definable sourceAtoms D)
    (hsub : D ⊆ (p ⁻¹' B) ×ˢ Metric.ball 0 1) :
    Definable sourceAtoms (Cone.mono (liftField p V) D Lx) := by
  obtain ⟨M⟩ := model_exists hB hb ha
  let W := transform M.R V
  let G := liftField p M.G
  let H := domain M.R D
  have hG : DefMap sourceAtoms univ G := by
    let q := DefMap.var (T := sourceAtoms) (X := Q × Plane)
    exact ((q.fst.map hp).pair q.snd).map M.known
  have haW : AnalyticOnNhd ℝ W (B ×ˢ Metric.closedBall (0 : Plane) 1) :=
    M.joint.mono (fun _ hz => ⟨hz.1,mem_univ _⟩)
  have hw (a : A) (hab : a ∈ B) : AnalyticOnNhd ℝ (fun z => W (a,z)) univ :=
    fun z _ => (M.joint (a,z) ⟨hab,mem_univ _⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hga (a : Q) : AnalyticOnNhd ℝ (fun z => G (a,z)) univ := M.analytic (p a)
  have hH : H ⊆ (p ⁻¹' B) ×ˢ Metric.ball 0 1 := by
    intro z hz
    have h := hsub hz
    exact ⟨h.1,(direct_unit M.gt _).mp h.2⟩
  let S := compactSystem B W haW
  have hi (a : Q) (z : Plane) (hz : (a,z) ∈ H) (hn : (G (a,z)).1 ≠ 0) :
      ∃ b : S.Index, (fun y => G (a,y)) = S.V b := by
    obtain ⟨hab,hz'⟩ := hH hz
    have he (w : Plane) : G (a,w) = W (p a,w) := M.eqn _ hab w
    rw [he z] at hn
    exact ⟨⟨p a,hab,z,hz',hn⟩,funext he⟩
  have hgraph : Definable sourceAtoms (Cone.mono G H Lx) :=
    global_square_match S (hc W haW hw) (compact_directions hB haW) hG hga
      (domain_definable M.gt hk) (fun _ hz => (hH hz).2) hi
  have he : EqOn G (transform M.R (liftField p V)) H := fun z hz => M.eqn _ (hH hz).1 z.2
  rw [mono_congr he] at hgraph
  rw [mono_change M.gt (fun _ hz => (hsub hz).2)]
  exact ((directEnds_definable M.gt).restrict hgraph (subset_univ _)).image

theorem analytic_square_pull (hc : CompactCoverage B) (hB : IsCompact B)
    (hb : Definable sourceAtoms B) (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hp : DefMap sourceAtoms univ p) (hk : Definable sourceAtoms D)
    (hsub : D ⊆ (p ⁻¹' B) ×ˢ Metric.ball 0 1) :
    Definable sourceAtoms (Cone.mono (liftField p V) D Lx) ∧
    Definable sourceAtoms (Cone.mono (liftField p V) D Ly) := by
  refine ⟨analytic_square_pull_x hc hB hb ha hp hk hsub,?_⟩
  let L := (Ly).prod Lx
  have hs (z : Plane) : ‖z.swap‖ = ‖z‖ := by simp [Prod.norm_def,max_comm]
  have ha' : AnalyticOnNhd ℝ (swapField V) (B ×ˢ Metric.closedBall (0 : Plane) 1) := by
    intro z hz
    have hm : z.2.swap ∈ Metric.closedBall 0 1 := by
      rw [mem_closedBall_zero_iff,hs]
      exact mem_closedBall_zero_iff.mp hz.2
    let q := fun w : A × Plane => (w.1,L w.2)
    have haq : AnalyticAt ℝ q z := analyticAt_fst.prod ((L.analyticAt _).comp analyticAt_snd)
    have h := (ha (q z) ⟨hz.1,hm⟩).comp haq
    exact (L.analyticAt _).comp h
  have hsub' : swapDomain D ⊆ (p ⁻¹' B) ×ˢ Metric.ball 0 1 := by
    intro z hz
    have h := hsub hz
    exact ⟨h.1,by simpa only [mem_ball_zero_iff,hs] using h.2⟩
  let r := DefMap.var (T := sourceAtoms) (X := Q × Plane)
  have hk' : Definable sourceAtoms (swapDomain D) := (r.fst.pair (r.snd.apply L)).test hk
  have hd := analytic_square_pull_x hc hB hb ha' hp hk' hsub'
  let q := DefMap.var (T := sourceAtoms) (X := Q × Ends)
  have he : Cone.mono (liftField p V) D Ly = {w : Q × Ends |
      (w.1,w.2.1.swap,w.2.2.swap) ∈ Cone.mono (swapField (liftField p V)) (swapDomain D) Lx} :=
    Set.ext fun w => mono_swap_iff w.1 w.2.1 w.2.2
  rw [he]
  exact (q.fst.pair ((q.snd.fst.apply L).pair (q.snd.snd.apply L))).test hd

theorem analytic_square_x (hc : CompactCoverage B) (hB : IsCompact B)
    (hb : Definable sourceAtoms B) (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hk : Definable sourceAtoms K) (hsub : K ⊆ B ×ˢ Metric.ball 0 1) :
    Definable sourceAtoms (Cone.mono V K Lx) :=
  analytic_square_pull_x hc hB hb ha DefMap.var hk hsub

theorem analytic_square (hc : CompactCoverage B) (hB : IsCompact B)
    (hb : Definable sourceAtoms B) (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hk : Definable sourceAtoms K) (hsub : K ⊆ B ×ˢ Metric.ball 0 1) :
    Definable sourceAtoms (Cone.mono V K Lx) ∧ Definable sourceAtoms (Cone.mono V K Ly) :=
  analytic_square_pull hc hB hb ha DefMap.var hk hsub

end Speissegger.Recovery
