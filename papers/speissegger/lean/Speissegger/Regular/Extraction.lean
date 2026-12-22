module

public import Speissegger.Regular.Model

/-!
# Finite extractions for collars and flanks

Larger finite truncations suffice. The omitted children in a requested
cutoff are then handled by the general tree estimates.
-/

@[expose] public section
noncomputable section

open Function Set Filter Topology
open Hilbert16 Hilbert16.Flags Hilbert16.Flags.Layout
open Transfer Generated
open scoped Classical
namespace Speissegger.Regular

variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {i r : Fin (n+1)} {M A B U p e : ℝ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  {T : L.Moving m A B U p} {ord : β × ℂ → Y} {V : L.View bg J r}

namespace Reading
variable (P : Reading V)

lemma surplus (d : ℝ) : ∃ j, d < P.s.rate j * (P.ρ/2) ∧ P.S.cut d ⊆ Finset.range j := by
  obtain ⟨j,hj,he⟩ := P.s.cut P.rate (2*|d|)
  refine ⟨j, by linarith only [hj,le_abs_self d], ?_⟩
  rw [← he]
  exact fun v hv => (P.S.mem_cut _ _).mpr (((P.S.mem_cut _ _).mp hv).trans
    (by linarith [le_abs_self d,abs_nonneg d]))

variable {D : ℕ → Tree n Y r.val}
  (hd : ∀ j x, V.Good x → P.row j x = (D j).root x)
include hd

lemma trunc_eq {x : Point n Y} (hx : V.Good x) (j : ℕ) :
    P.s.trunc j (P.Q x) =
      (∑ v ∈ Finset.range j, Expansion.weight (coord r) (-P.S.rate v) * (D v).root : Point n Y → ℂ) x := by
  simp only [Series.trunc, Finset.sum_apply, Pi.mul_apply]
  exact Finset.sum_congr rfl fun v _ => by rw [P.row_identity, hd _ _ hx]

lemma extract [m.NeBot] (h : T.Inputs bg J K ord) (hs : P.Safe A)
    (d ε : ℝ) (he : ε ∈ Ioc (0:ℝ) 1) : ∃ s : Finset ℕ,
    P.S.cut d ⊆ s ∧ Expansion.Estimate (T.points 0 (T.collar r ε)) (T.re r)
      (T.eval ord P.value - ∑ v ∈ s, Expansion.weight (T.Z r) (-P.S.rate v) * T.eval ord (D v).root) d := by
  obtain ⟨j,hj,hu⟩ := P.surplus d
  obtain ⟨C,hC⟩ := P.estimate h hs hj
  refine ⟨Finset.range j, hu, C, Eventually.filter_mono (T.collar_zone _ _ he) ?_⟩
  filter_upwards [hC, V.good h] with x h' hx
  have hv := P.trunc_eq hd hx j
  simp only [Finset.sum_apply, Pi.mul_apply] at hv
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply]
  change ‖_ - P.s.trunc j (P.Q (T.point ord x))‖ ≤ _ at h'
  rw [hv] at h'
  exact h'

lemma side_extract (hk : K ⊆ J) (e : ℝ) : ∃ s : Finset ℕ, P.S.cut e ⊆ s ∧
    Expansion.Estimate (L.sideFilter bg K r) (height r)
      (P.value - ∑ v ∈ s, Expansion.weight (coord r) (-P.S.rate v) * (D v).root) e := by
  obtain ⟨j,hj,hu⟩ := P.surplus (e+1)
  have he : e < e+1 := lt_add_one e
  refine ⟨Finset.range j, fun v hv => hu ((P.S.mem_cut _ _).mpr
    (((P.S.mem_cut _ _).mp hv).trans he.le)), side_surplus he ?_⟩
  filter_upwards [P.safe] with A hs β m _ B U p T ord N hu
  have h := hu.mono hk
  obtain ⟨C,hC⟩ := P.estimate h hs hj
  refine ⟨C, Eventually.filter_mono (T.flank_le _ _) ?_⟩
  filter_upwards [hC, V.good h] with x h' hx
  change ‖_ - P.s.trunc j (P.Q (T.point ord x))‖ ≤ _ at h'
  rw [P.trunc_eq hd hx j] at h'
  exact h'

omit hd in
lemma side_value (hi : r ≤ i) (hk : K ⊆ J) :
    Expansion.Subexponential (L.sideFilter bg K i) (height i) P.value := by
  intro a ha
  refine side_surplus (neg_lt_zero.mpr ha) ?_
  filter_upwards [P.safe] with A hs β m _ B U p T ord H hx
  exact Expansion.Estimate.of_bound ((P.unit (hx.mono hk) hs).filter_mono
    ((T.flank_le _ _).trans (T.zone_le hi 0)))

end Reading
end Speissegger.Regular
