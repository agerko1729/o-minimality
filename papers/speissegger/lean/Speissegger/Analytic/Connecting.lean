module

public import Speissegger.Analytic.Hits

@[expose] public section

/-! # Definability of marked first hits in a compact analytic family -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns
namespace Speissegger.Analytic
open Recovery

set_option autoImplicit false

local notation "O" => Metric.ball (0 : Plane) 1
local notation "K" => Metric.closedBall (0 : Plane) 1

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {V : A × Plane → Plane} {H Y : Set (A × Plane)}

theorem markedHits_definable (hh : CompactCoverage (B ×ˢ K)) (hB : IsCompact B)
    (hb : Definable sourceAtoms B) (ha : AnalyticOnNhd ℝ V (B ×ˢ K))
    (hH : Definable sourceAtoms H) (hY : Definable sourceAtoms Y) (hsub : within B H) :
    Definable sourceAtoms (markedHits B V H Y) := by
  let C := B ×ˢ K
  have hC : IsCompact C := hB.prod (isCompact_closedBall _ _)
  have hk : Definable sourceAtoms K := by
    rw [← closure_ball (0:Plane) (one_ne_zero : (1:ℝ) ≠ 0)]
    exact (Itinerary.plane_ball _ _).closure
  let c := DefMap.var (T := sourceAtoms) (X := A × Plane)
  have hc : Definable sourceAtoms C := (c.fst.test hb).inter (c.snd.test hk)
  let X := fun w : (A × Plane) × Plane => V (w.1.1,w.2)
  have hX : AnalyticOnNhd ℝ X (C ×ˢ K) := fun w hw =>
    (ha (w.1.1,w.2) ⟨hw.1.1,hw.2⟩).comp_of_eq
      ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl
  let W := Prod.fst ⁻¹' C ∩ component H Y
  let I := {w : (A × Plane) × Plane | (w.1.1,w.2) ∈ H \ Y} \ component H Y
  let p := DefMap.var (T := sourceAtoms) (X := (A × Plane) × Plane)
  have hW : Definable sourceAtoms W := (p.fst.test hc).inter (named_component hH hY)
  have hI : Definable sourceAtoms I :=
    ((p.fst.fst.pair p.snd).test (hH.inter hY.compl)).inter (named_component hH hY).compl
  have hws : W ⊆ C ×ˢ O := fun _ hz => ⟨hz.1,connecting_subset _ _ _ hz.2⟩
  have his : within C I := fun a ha _ hz => hsub a.1 ha.1 hz.1.1
  have hconn (a : A × Plane) (ha : a ∈ C) : IsPreconnected (sliceAt W a) := by
    have he : sliceAt W a = connecting (sliceAt H a.1) (sliceAt Y a.1) a.2 :=
      Set.ext fun _ => ⟨And.right,fun h => ⟨ha,h⟩⟩
    rw [he]
    exact isPreconnected_connectedComponentIn
  have hdis (a : A × Plane) (_ : a ∈ C) : Disjoint (sliceAt I a) (sliceAt W a) :=
    Set.disjoint_left.mpr fun _ hi hw => hi.2 hw.2
  have hd := Recovery.analytic_marked_returns hh hC hc hX hW hI hws his hconn hdis
  let r := DefMap.var (T := sourceAtoms) (X := (A × Ends) × Plane)
  let proj := ((r.fst.fst.pair r.fst.snd.fst).pair r.fst.snd).pair r.snd
  have he : markedHits B V H Y = {w | (w.1.1,w.1.2.2) ∈ Y ∧
      (((w.1.1,w.1.2.1),w.1.2),w.2) ∈ markedReturns X W I} := by
    ext ⟨⟨a,x,y⟩,z⟩
    let D := connecting (sliceAt H a) (sliceAt Y a) x
    let F := fun p => V (a,p)
    have hF (hab : a ∈ B) : AnalyticOnNhd ℝ F O := fun p hp =>
      (ha (a,p) ⟨hab,Metric.ball_subset_closedBall hp⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    change (a ∈ B ∧ x ∈ O ∧ (a,y) ∈ Y ∧ y ∈ D ∧ Marked F (sliceAt H a \ sliceAt Y a) x y z) ↔
      (a,y) ∈ Y ∧ ((a,x) ∈ C ∧ x ∈ D) ∧ ((a,x) ∈ C ∧ y ∈ D) ∧
        Marked F ((sliceAt H a \ sliceAt Y a) \ D) x y z
    constructor
    · rintro ⟨hab,hx,hy,hz,hm⟩
      have hax : (a,x) ∈ C := ⟨hab,Metric.ball_subset_closedBall hx⟩
      exact ⟨hy,⟨hax,connecting_start _ _ _ hx⟩,⟨hax,hz⟩,
        (marked_connecting_iff (hF hab) (hsub a hab) hx (connecting_subset _ _ _ hz) hy).mp hm⟩
    rintro ⟨hy,⟨⟨hab,_⟩,hx⟩,⟨_,hz⟩,hm⟩
    have hxo := connecting_subset _ _ _ hx
    exact ⟨hab,hxo,hy,hz,
      (marked_connecting_iff (hF hab) (hsub a hab) hxo (connecting_subset _ _ _ hz) hy).mpr hm⟩
  rw [he]
  exact ((r.fst.fst.pair r.fst.snd.snd).test hY).inter (proj.test hd)

end Speissegger.Analytic
