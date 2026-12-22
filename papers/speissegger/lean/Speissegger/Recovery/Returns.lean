module

public import Speissegger.Recovery.Boxes
public import Speissegger.Recovery.Depth

@[expose] public section

/-!
# First return and marked return in a compact analytic family

The section can be any preconnected definable set in the unit
square. Its two marked endpoints may coincide. The interior
restriction need only be disjoint from the section. We retain all
points of the physical arc as possible marks.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns

namespace Speissegger.Recovery

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {V : A × Plane → Plane} {W H : Set (A × Plane)}

theorem analytic_marked_returns (hc : CompactCoverage B) (hB : IsCompact B)
    (hb : Definable sourceAtoms B) (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hsw : W ⊆ B ×ˢ Metric.ball 0 1) (hsh : within B H)
    (hconn : ∀ a ∈ B, IsPreconnected (sliceAt W a))
    (hd : ∀ a ∈ B, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (markedReturns V W H) := by
  obtain ⟨n,hn⟩ := analytic_depth hB hb ha hw
  have hk := analytic_chains hc hB hb ha hh hsh n
  let p := DefMap.var (T := sourceAtoms) (X := (A × Ends) × Plane)
  have he : markedReturns V W H = {w | (w.1.1,w.1.2.1) ∈ W ∧ (w.1.1,w.1.2.2) ∈ W ∧
      (((w.2 = w.1.2.1 ∨ w.2 = w.1.2.2) ∧ w.1 ∈ both B ∩ chains V H n) ∨
        (w.1 ∈ both B ∧ w ∈ joints V H n))} := by
    refine Set.ext fun ⟨⟨a,x,y⟩,z⟩ => and_congr_right fun hx => and_congr_right fun hy => ?_
    have hab : a ∈ B := (hsw hx).1
    have hS : sliceAt W a ⊆ Metric.ball 0 1 := fun _ hp => (hsw hp).2
    have hxy : (a,x,y) ∈ both B := ⟨hab,hS hx,hS hy⟩
    have hdepth γ t (h : Segment (fun p => V (a,p)) (sliceAt H a) γ 0 t)
        (h₀ : γ 0 = x) (h₁ : γ t = y) : Bounded (fun p => V (a,p)) (sliceAt H a) γ t n := by
      have hst : γ 0 ∈ sliceAt W a := h₀.symm ▸ hx
      have hfi : γ t ∈ sliceAt W a := h₁.symm ▸ hy
      exact hn a hab _ γ t (hconn a hab) hS
        (segment_maps h (hS hst) (hS hfi) (hsh a hab)) (hd a hab) h hst hfi
    simp only [mem_inter_iff,hxy,true_and]
    exact marked_iff hdepth
  rw [he]
  exact ((p.fst.fst.pair p.fst.snd.fst).test hw).inter
    (((p.fst.fst.pair p.fst.snd.snd).test hw).inter
      ((((plane_eq p.snd p.fst.snd.fst).union (plane_eq p.snd p.fst.snd.snd)).inter
        (p.fst.test hk)).union (boxed_joints hh hsh hk)))

theorem analytic_returns (hc : CompactCoverage B) (hB : IsCompact B)
    (hb : Definable sourceAtoms B) (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hsw : W ⊆ B ×ˢ Metric.ball 0 1) (hsh : within B H)
    (hconn : ∀ a ∈ B, IsPreconnected (sliceAt W a))
    (hd : ∀ a ∈ B, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (returns V W H) :=
  returns_definable_of_marks (analytic_marked_returns hc hB hb ha hw hh hsw hsh hconn hd)

end Speissegger.Recovery
