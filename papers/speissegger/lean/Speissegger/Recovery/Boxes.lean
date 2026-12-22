module

public import Speissegger.Recovery
public import Speissegger.ItineraryBalls

@[expose] public section

/-!
# Definability of finite chains in one analytic chart

A leg may start or end outside the prescribed interior set. We
therefore add two endpoint parameters to the domain test. Only
the original family of fields needs scalar coverage.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns

namespace Speissegger.Recovery

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {V : A × Plane → Plane} {H : Set (A × Plane)}

def both (B : Set A) : Set (A × Ends) :=
  {w | w.1 ∈ B ∧ w.2.1 ∈ Metric.ball 0 1 ∧ w.2.2 ∈ Metric.ball 0 1}

def within (B : Set A) (H : Set (A × Plane)) : Prop :=
  ∀ a ∈ B, sliceAt H a ⊆ Metric.ball 0 1

theorem both_definable (hb : Definable sourceAtoms B) : Definable sourceAtoms (both B) := by
  let p := DefMap.var (T := sourceAtoms) (X := A × Ends)
  have h := Itinerary.plane_ball (L := sourceAtoms) 0 1
  exact (p.fst.test hb).inter ((p.snd.fst.test h).inter (p.snd.snd.test h))

theorem analytic_leg (hc : CompactCoverage B) (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hh : Definable sourceAtoms H) (hs : within B H) :
    Definable sourceAtoms (both B ∩ chains V H 0) := by
  let π := fun w : A × Ends => w.1
  let V' := liftField π V
  let H' := {w : (A × Ends) × Plane | w.1 ∈ both B ∧
    ((w.1.1,w.2) ∈ H ∨ w.2 = w.1.2.1 ∨ w.2 = w.1.2.2)}
  let p := DefMap.var (T := sourceAtoms) (X := (A × Ends) × Plane)
  let q := DefMap.var (T := sourceAtoms) (X := A × Ends)
  have hh' : Definable sourceAtoms H' := (p.fst.test (both_definable hb)).inter
    (((p.fst.fst.pair p.snd).test hh).union
      ((plane_eq p.snd p.fst.snd.fst).union (plane_eq p.snd p.fst.snd.snd)))
  have hsub : H' ⊆ (π ⁻¹' B) ×ˢ Metric.ball 0 1 := by
    rintro ⟨⟨a,x,y⟩,z⟩ ⟨⟨hab,hx,hy⟩,hm⟩
    refine ⟨hab,?_⟩
    rcases hm with h | h | h
    · exact hs a hab h
    · exact h.symm ▸ hx
    exact h.symm ▸ hy
  obtain ⟨hx,hy⟩ := analytic_square_pull hc hB hb ha q.fst hh' hsub
  let M := fun i => {w : A × Ends | (w,w.2) ∈ Cone.mono V' H' (Geometry.axis i)}
  have he : both B ∩ chains V H 0 = both B ∩ (M true ∪ M false) := by
    refine Set.ext fun w => and_congr_right fun hw => ?_
    have he (i : Bool) : w ∈ M i ↔ Dulac.Surface.Runs (fun z => V (w.1,z))
        {z | (z ∈ sliceAt H w.1 ∨ z=w.2.1 ∨ z=w.2.2) ∧ Geometry.axis i (V (w.1,z)) ≠ 0}
        w.2.1 w.2.2 := by
      change Dulac.Surface.Runs (fun z => V (w.1,z))
        {z | (w ∈ both B ∧ (z ∈ sliceAt H w.1 ∨ z=w.2.1 ∨ z=w.2.2)) ∧
          Geometry.axis i (V (w.1,z)) ≠ 0} w.2.1 w.2.2 ↔ _
      simp only [hw,true_and]
    constructor
    · rintro ⟨_ | _,h⟩
      · exact .inr ((he false).mpr h)
      exact .inl ((he true).mpr h)
    rintro (h | h)
    · exact ⟨true,(he true).mp h⟩
    exact ⟨false,(he false).mp h⟩
  rw [he]
  exact (both_definable hb).inter (((q.pair q.snd).test hx).union ((q.pair q.snd).test hy))

theorem boxed_joints {n : ℕ} (hh : Definable sourceAtoms H) (hs : within B H)
    (hk : Definable sourceAtoms (both B ∩ chains V H n)) :
    Definable sourceAtoms {w : (A × Ends) × Plane | w.1 ∈ both B ∧ w ∈ joints V H n} := by
  let C := both B ∩ chains V H n
  let p := DefMap.var (T := sourceAtoms) (X := (A × Ends) × Plane)
  have he : {w : (A × Ends) × Plane | w.1 ∈ both B ∧ w ∈ joints V H n} =
      {w | (w.1.1,w.2) ∈ H ∧ (w.1.1,w.1.2.1,w.2) ∈ C ∧ (w.1.1,w.2,w.1.2.2) ∈ C} := by
    ext ⟨⟨a,x,y⟩,z⟩
    constructor
    · rintro ⟨⟨ha,hx,hy⟩,hz,h,k⟩
      have hz' := hs a ha hz
      exact ⟨hz,⟨⟨ha,hx,hz'⟩,h⟩,⟨⟨ha,hz',hy⟩,k⟩⟩
    rintro ⟨hz,⟨⟨ha,hx,_⟩,h⟩,⟨⟨_,_,hy⟩,k⟩⟩
    exact ⟨⟨ha,hx,hy⟩,hz,h,k⟩
  rw [he]
  exact ((p.fst.fst.pair p.snd).test hh).inter
    (((p.fst.fst.pair (p.fst.snd.fst.pair p.snd)).test hk).inter
      ((p.fst.fst.pair (p.snd.pair p.fst.snd.snd)).test hk))

theorem analytic_chains (hc : CompactCoverage B) (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hh : Definable sourceAtoms H) (hs : within B H) (n : ℕ) :
    Definable sourceAtoms (both B ∩ chains V H n) := by
  induction n with
  | zero => exact analytic_leg hc hB hb ha hh hs
  | succ n ih =>
    have he : both B ∩ chains V H (n+1) = (both B ∩ chains V H n) ∪
        {w | ∃ z, w ∈ both B ∧ (w,z) ∈ joints V H n} := by
      ext w
      constructor
      · rintro ⟨hw,h | ⟨z,h⟩⟩
        · exact .inl ⟨hw,h⟩
        exact .inr ⟨z,hw,h⟩
      rintro (⟨hw,h⟩ | ⟨z,hw,h⟩)
      · exact ⟨hw,.inl h⟩
      exact ⟨hw,.inr ⟨z,h⟩⟩
    rw [he]
    exact ih.union (boxed_joints hh hs ih).ex

end Speissegger.Recovery
