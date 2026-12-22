module

public import Speissegger.Cycles.Part
public import Speissegger.Cycles.Circuit

@[expose] public section

/-!
# Periodic arcs at singular limits

Holding the initial point as an extra parameter makes one circuit a
first return to a connected singleton. Its positive initial arcs inherit
the subdivision bound. Setting the mark equal to the origin recovers
one full circuit. There is no regularity condition on the reference path.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
namespace Speissegger.Cycles
open Frechet

set_option autoImplicit false

variable {A : Type} {B : Set A} {V : A × Plane → Plane} {O : Set Plane}
    {S : Set (A × Plane)} {g : A → ℝ → Plane} {M : Gauge}

def loopArcs (M : Gauge) (V : A × Plane → Plane) (B : Set A) (O : Set Plane)
    (g : A → ℝ → Plane) (S : Set (A × Plane)) : Set ((A × Ends) × ℝ) :=
  {w | let a := w.1.1
       let x := w.1.2.1
       let z := w.1.2.2
       a ∈ B ∧ x ∈ O ∧ Part M (g a) (field V a) ((O \ {x}) \ sliceAt S a) x x z w.2}

theorem loopArcs_iff {a : A} {x z : Plane} {e : ℝ} :
    ((a,x,z),e) ∈ loopArcs M V B O g S ↔ a ∈ B ∧ ∃ T η, Circuit (field V a) O x η T ∧
      (∀ t ∈ Ioo 0 T, (a,η t) ∉ S) ∧ ∃ q ∈ Ioc 0 T, η q = z ∧ Close M (g a) η 0 1 0 q e := by
  constructor
  · rintro ⟨ha,hx,T,η,h,h₀,h₁,hq⟩
    exact ⟨ha,T,η,⟨⟨h.lt,h.deriv,h.regular,fun s hs => (h.inside s hs).1⟩,hx,h₀,h₁⟩,
      fun t ht => (h.inside t ht).2,hq⟩
  rintro ⟨ha,T,η,h,hs,hq⟩
  exact ⟨ha,h.mem,T,η,⟨h.seg.lt,h.seg.deriv,h.seg.regular,fun t ht => ⟨h.seg.inside t ht,hs t ht⟩⟩,
    h.start,h.stop,hq⟩

theorem loopArcs_diag {a : A} {x : Plane} {e : ℝ} :
    ((a,x,x),e) ∈ loopArcs M V B O g S ↔ a ∈ B ∧ ∃ T η, Circuit (field V a) O x η T ∧
      (∀ t ∈ Ioo 0 T, (a,η t) ∉ S) ∧ Close M (g a) η 0 1 0 T e := by
  rw [loopArcs_iff]
  constructor
  · rintro ⟨ha,T,η,h,hs,q,hq,he,hc⟩
    rcases hq.2.eq_or_lt with rfl | hl
    · exact ⟨ha,_,η,h,hs,hc⟩
    exact ((h.seg.inside q ⟨hq.1,hl⟩).2 he).elim
  rintro ⟨ha,T,η,h,hs,hc⟩
  exact ⟨ha,T,η,h,hs,T,⟨h.seg.lt,le_rfl⟩,h.stop,hc⟩

abbrev liftField (V : A × Plane → Plane) := fun w : (A × Plane) × Plane => V (w.1.1,w.2)

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem loopArcs_named {K : Set (A × Plane)} (h : Access (liftField V) K O)
    (hB : Definable sourceAtoms B) (hin : B ×ˢ O ⊆ K) (hout : K ⊆ Prod.fst ⁻¹' B)
    (hg : Reference B g) (hS : Definable sourceAtoms S) :
    Definable sourceAtoms (loopArcs M V B O g S) := by
  let W := {w : (A × Plane) × Plane | w.1 ∈ B ×ˢ O ∧ w.2 = w.1.2}
  let H := {w : (A × Plane) × Plane | w.2 ∈ (O \ {w.1.2}) \ sliceAt S w.1.1}
  let p := DefMap.var (T := sourceAtoms) (X := (A × Plane) × Plane)
  have he := def_eq p.snd p.fst.snd
  have hw : Definable sourceAtoms W := (p.fst.test (def_prod hB h.rules.phase)).inter he
  have hh : Definable sourceAtoms H := ((p.snd.test h.rules.phase).inter he.compl).inter
    ((p.fst.fst.pair p.snd).test hS).compl
  have hs : W ⊆ K ×ˢ O := fun _ hw => ⟨hin hw.1,hw.2.symm ▸ hw.1.2⟩
  have ht : ∀ a ∈ K, sliceAt H a ⊆ O := fun _ _ _ hz => hz.1.1
  have hc : ∀ a ∈ K, IsPreconnected (sliceAt W a) := fun _ _ =>
    (show (sliceAt W _).Subsingleton from fun _ hx _ hy => hx.2.trans hy.2.symm).isPreconnected
  have hd : ∀ a ∈ K, Disjoint (sliceAt H a) (sliceAt W a) :=
    fun _ _ => Set.disjoint_left.mpr fun _ hx hy => hx.1.2 hy.2
  have hg' : Reference K (fun w => g w.1) := by
    let q := DefMap.var (T := sourceAtoms) (X := (A × Plane) × ℝ)
    have hm := def_prod h.rules.base (def_interval (DefMap.var (T := sourceAtoms) (X := ℝ)))
    exact ⟨hg.named.comp ((q.fst.fst.pair q.snd).restrict hm (subset_univ _))
      (fun _ hz => ⟨hout hz.1,hz.2⟩),fun _ hz => hg.cont _ (hout hz)⟩
  have hi := h.initial M hg' hw hh hs ht hc hd
  let w := DefMap.var (T := sourceAtoms) (X := (A × Ends) × ℝ)
  let x := w.fst.snd.fst
  let v := (w.fst.fst.pair x).pair (x.pair x)
  convert ((v.pair w.fst.snd.snd).pair w.snd).test hi using 1
  apply Set.ext
  rintro ⟨⟨a,x,z⟩,e⟩
  exact ⟨fun h => ⟨⟨⟨h.1,h.2.1⟩,rfl⟩,⟨⟨h.1,h.2.1⟩,rfl⟩,h.2.2⟩,
    fun h => ⟨h.1.1.1,h.1.1.2,h.2.2⟩⟩

theorem polynomial_loopArcs {d : ℕ} (hp : PolynomialFamily d V) (hv : DefMap sourceAtoms univ V)
    (hg : Reference univ g) (hS : Definable sourceAtoms S) :
    Definable sourceAtoms (loopArcs M V univ univ g S) := by
  have hpoly : PolynomialFamily d (liftField V) := fun w => hp w.1
  let p := DefMap.var (T := sourceAtoms) (X := (A × Plane) × Plane)
  have hmap : DefMap sourceAtoms univ (liftField V) := (p.fst.fst.pair p.snd).map hv
  exact loopArcs_named (polynomial_access hpoly hmap) .full (subset_univ _) (fun _ _ => mem_univ _) hg hS

theorem analytic_loopArcs (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hg : Reference B g) (hS : Definable sourceAtoms S) :
    Definable sourceAtoms (loopArcs M V B (Metric.ball 0 1) g S) := by
  let K := B ×ˢ Metric.closedBall (0:Plane) 1
  have hk : IsCompact K := hB.prod (isCompact_closedBall _ _)
  have hh : Definable sourceAtoms K := def_prod hb (Recovery.closedSquare_definable 1)
  have ht : AnalyticOnNhd ℝ (liftField V) (K ×ˢ Metric.closedBall (0:Plane) 1) := by
    intro w hw
    exact (ha (w.1.1,w.2) ⟨hw.1.1,hw.2⟩).comp_of_eq
      ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl
  exact loopArcs_named (analytic_access hk hh ht) hb (fun _ hz => ⟨hz.1,Metric.ball_subset_closedBall hz.2⟩)
    (fun _ hz => hz.1) hg hS

end Speissegger.Cycles
