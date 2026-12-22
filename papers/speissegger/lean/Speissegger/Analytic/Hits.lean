module

public import Speissegger.Recovery.Returns
public import Speissegger.Access

@[expose] public section

/-!
# First hits with a connecting component in the analytic chart

The test for the endpoints is made in the set of points of the
chart outside the allowed interior, together with the outlet and
the initial point. The first return to the component of the
initial point is exactly the first hit subject to this test.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns
namespace Speissegger.Analytic
open Recovery

set_option autoImplicit false

local notation "O" => Metric.ball (0 : Plane) 1
local notation "K" => Metric.closedBall (0 : Plane) 1

def connecting (H Y : Set Plane) (x : Plane) : Set Plane :=
  connectedComponentIn (O ∩ (Hᶜ ∪ Y ∪ {x})) x

theorem connecting_start (H Y : Set Plane) (x : Plane) (hx : x ∈ O) :
    x ∈ connecting H Y x := mem_connectedComponentIn ⟨hx,.inr (mem_singleton x)⟩

theorem connecting_subset (H Y : Set Plane) (x : Plane) : connecting H Y x ⊆ O :=
  (connectedComponentIn_subset _ _).trans inter_subset_left

theorem connecting_of_preconnected {H Y L : Set Plane} {x y : Plane}
    (h : IsPreconnected L) (hO : L ⊆ O) (hL : L ⊆ Hᶜ ∪ Y ∪ {x}) (hx : x ∈ L) (hy : y ∈ L) :
    y ∈ connecting H Y x :=
  h.subset_connectedComponentIn hx (subset_inter hO hL) hy

theorem hit_avoids_start {X : Plane → Plane} {H Y : Set Plane} {γ : ℝ → Plane} {t : ℝ}
    (h : Segment X (H \ Y) γ 0 t) (ha : ∀ s ∈ Icc 0 t, AnalyticAt ℝ X (γ s))
    (hy : γ t ∈ Y) {s : ℝ} (hs : s ∈ Ioo 0 t) : γ s ≠ γ 0 := by
  intro he
  have g : Transport.Arc X (γ 0) (γ t) t γ :=
    ⟨h.lt, rfl, rfl, fun q hq => ⟨h.deriv q hq, ha _ hq⟩⟩
  have hh := g.cut hs.1.le (sub_pos.mpr hs.2) (show s + (t-s) ≤ t by linarith)
  rw [he] at hh
  have heq : γ (t-s) = γ t := by
    simpa only [sub_add_cancel] using
      g.agree hh (sub_nonneg.mpr hs.2.le) (sub_le_self _ hs.1.le) le_rfl
  exact (h.inside _ ⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩).2 (heq.symm ▸ hy)

theorem marked_connecting_iff {X : Plane → Plane} {H Y : Set Plane} {x y z : Plane}
    (ha : AnalyticOnNhd ℝ X O) (hi : H ⊆ O) (hx : x ∈ O) (hy : y ∈ O) (hY : y ∈ Y) :
    Marked X (H \ Y) x y z ↔ Marked X ((H \ Y) \ connecting H Y x) x y z := by
  constructor
  · rintro ⟨t,γ,h,h₀,h₁,hz⟩
    have hmap := segment_maps h (h₀.symm ▸ hx) (h₁.symm ▸ hy) (sdiff_subset.trans hi)
    refine ⟨t,γ,⟨h.lt,h.deriv,h.regular,fun s hs => ⟨h.inside s hs,fun hc => ?_⟩⟩,h₀,h₁,hz⟩
    rcases (connectedComponentIn_subset _ _ hc).2 with (hout | hin) | hstart
    · exact hout (h.inside s hs).1
    · exact (h.inside s hs).2 hin
    exact hit_avoids_start h (fun t ht => ha _ (hmap ht)) (h₁.symm ▸ hY) hs
      ((mem_singleton_iff.mp hstart).trans h₀.symm)
  rintro ⟨t,γ,h,h₀,h₁,hz⟩
  exact ⟨t,γ,⟨h.lt,h.deriv,h.regular,fun s hs => (h.inside s hs).1⟩,h₀,h₁,hz⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {V : A × Plane → Plane} {H Y : Set (A × Plane)}

def component (H Y : Set (A × Plane)) : Set ((A × Plane) × Plane) :=
  {w | w.2 ∈ connecting (sliceAt H w.1.1) (sliceAt Y w.1.1) w.1.2}

theorem named_component (hH : Definable sourceAtoms H) (hY : Definable sourceAtoms Y) :
    Definable sourceAtoms (component H Y) := by
  let p := DefMap.var (T := sourceAtoms) (X := (A × Plane) × Plane)
  let q := p.fst.fst.pair p.snd
  let U := {w : (A × Plane) × Plane |
    w.2 ∈ O ∩ ((sliceAt H w.1.1)ᶜ ∪ sliceAt Y w.1.1 ∪ {w.1.2})}
  have hU : Definable sourceAtoms U :=
    (p.snd.test (Itinerary.plane_ball _ _)).inter
      (((q.test hH.compl).union (q.test hY)).union (plane_eq p.snd p.fst.snd))
  exact (p.fst.pair (p.fst.snd.pair p.snd)).test (family_components source_tests hU)

def markedHits (B : Set A) (V : A × Plane → Plane) (H Y : Set (A × Plane)) :
    Set ((A × Ends) × Plane) :=
  {w | w.1.1 ∈ B ∧ w.1.2.1 ∈ O ∧ (w.1.1,w.1.2.2) ∈ Y ∧
    w.1.2.2 ∈ connecting (sliceAt H w.1.1) (sliceAt Y w.1.1) w.1.2.1 ∧
    Marked (fun q => V (w.1.1,q)) (sliceAt H w.1.1 \ sliceAt Y w.1.1) w.1.2.1 w.1.2.2 w.2}

def hits (B : Set A) (V : A × Plane → Plane) (H Y : Set (A × Plane)) : Set (A × Ends) :=
  {w | w.1 ∈ B ∧ w.2.1 ∈ O ∧ (w.1,w.2.2) ∈ Y ∧ w.2.2 ∈ connecting (sliceAt H w.1) (sliceAt Y w.1) w.2.1 ∧
    Travel (fun q => V (w.1,q)) (sliceAt H w.1 \ sliceAt Y w.1) w.2.1 w.2.2}

theorem hits_of_marks (h : Definable sourceAtoms (markedHits B V H Y)) :
    Definable sourceAtoms (hits B V H Y) := by
  let p := DefMap.var (T := sourceAtoms) (X := A × Ends)
  have he : hits B V H Y = {w | (w,w.2.1) ∈ markedHits B V H Y} :=
    Set.ext fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => ⟨Travel.first,Marked.travel⟩
  rw [he]
  exact (p.pair p.snd.fst).test h

end Speissegger.Analytic
