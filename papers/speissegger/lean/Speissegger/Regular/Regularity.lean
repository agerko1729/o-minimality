module

public import Speissegger.Regular.Model

/-!
# Holomorphy, convergence and freezing of the genuine clock reading

The same function works both as the live function and at every frozen order.
The complex perturbations tested by the halo differ by at most one eventually.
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

lemma hol {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {u : X → Point n Y} {x : X} (hy : (u x).2 ∈ J) (hh : P.Q (u x) ∈ region P.R P.k)
    (hz : ∀ j ≤ r, AnalyticAt ℂ (fun x => (u x).1 j) x)
    (ho : AnalyticAt ℂ (fun x => (u x).2) x) :
    AnalyticAt ℂ (fun x => P.value (u x)) x := by
  have hl : AnalyticAt ℂ (fun x => P.D.low r (u x)) x :=
    (Finset.analyticAt_fun_sum _ (fun j hj =>
      analyticAt_const.mul (hz _ (Finset.mem_Iio.mp hj).le))).add ((P.D.analytic _ hy).comp_of_eq ho rfl)
  have hq : AnalyticAt ℂ (fun x => P.Q (u x)) x := (analyticAt_const.mul (hz r le_rfl)).add hl
  exact (P.rep.analytic _ hh).comp_of_eq hq rfl

variable [m.NeBot] (h : T.Inputs bg J K ord) (hs : P.Safe A)
include h hs

lemma analytic : ∀ᶠ x in T.points 0 (T.zone r), AnalyticAt ℂ P.value (T.point ord x) := by
  filter_upwards [(h.band.higher (Fin.zero_le r)).mem, P.zone_region h hs] with x hx hv
  exact (P.rep.analytic _ hv).comp_of_eq (P.D.high_analytic (z := T.point ord x) (h.subset hx) r P.ρ) rfl

lemma regular (hr : r ≤ i) : T.Regular i 0 (T.zone i) (T.eval ord P.value) := by
  have hh : ∀ᶠ x in T.points 0 (T.zone r),
      AnalyticAt ℂ (Moving.sectionAt x.1 (T.eval ord P.value)) x.2 := by
    filter_upwards [P.D.high_hol (s := r) (ρ := P.ρ) h, P.zone_region h hs] with x hx hv
    exact (P.rep.analytic _ hv).comp_of_eq hx rfl
  exact .of_hol (hh.filter_mono (T.zone_le hr 0)) (.bounded ((P.unit h hs).filter_mono (T.zone_le hr 0)))

lemma joint [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (hr : r ≤ i) : T.Joint ord i P.value := by
  have ht : ∀ᶠ x in T.points 0 (T.zone r), ∀ j ≤ r, AnalyticAt ℂ (Moving.sectionAt x.1 (T.Z j)) x.2 :=
    eventually_all.mpr fun _j => eventually_all.mpr fun hj => (T.Z_hol hj 0).filter_mono (T.sectors 0 r)
  refine Eventually.filter_mono (T.zone_le hr 0) ?_
  filter_upwards [(h.band.higher (Fin.zero_le r)).mem, P.zone_region h hs, ht] with x hx hv hz
  have ha : AnalyticAt ℂ (T.loose P.value x.1) (x.2,ord x) := P.hol
    (u := fun y : ℂ × Y => (fun j => T.Z j (x.1,y.1), y.2))
    (h.subset hx) hv (fun j hj => (hz j hj).comp_of_eq analyticAt_fst rfl) analyticAt_snd
  exact ha.restrictScalars.contDiffAt

lemma halo (hi : r ≤ i) (e : ℝ) :
    ∀ᶠ v in T.halo ord i e, AnalyticAt ℂ P.value v.2 ∧ ‖P.value v.2‖ ≤ 1 := by
  have ht := (T.halo_zone ord i e).mono_right (T.zone_le hi 0)
  have ha := P.D.high_halo h hi P.ρ e
  have hv := (T.re_large r 0).comp ht
  have hb : 0 < P.ρ/4 := div_pos P.rate (by norm_num)
  have hl : ∀ᶠ v in T.halo ord i e, P.ρ/4 * T.re r v.1 ≤ (P.Q v.2).re := by
    filter_upwards [ha, ht.eventually (P.lower h hs), (hv.const_mul_atTop hb).eventually_ge_atTop 1]
      with v ha hl hw
    have hh := (Complex.abs_re_le_norm _).trans ha.2
    change |(P.Q v.2 - T.eval ord P.Q v.1).re| ≤ 1 at hh
    rw [Complex.sub_re, abs_le] at hh
    change 1 ≤ P.ρ/4 * T.re r v.1 at hw
    linarith only [hh.1, hl, hw]
  have hu : ∀ᶠ v in T.halo ord i e, ‖P.Q v.2‖ ≤ (2*P.ρ+1) * T.modulus r v.1 := by
    have hm := (T.modulus_sector r 0).comp (ht.mono_right (T.sectors 0 r))
    filter_upwards [ha, ht.eventually (P.upper h), hm.eventually_ge_atTop 1] with v ha hu hw
    have hh : ‖P.Q v.2 - T.eval ord P.Q v.1‖ ≤ 1 := ha.2
    change 1 ≤ T.modulus r v.1 at hw
    linarith only [norm_sub_norm_le (P.Q v.2) (T.eval ord P.Q v.1), hh, hu, hw]
  have hr := inside (D := P.R) (k := P.k) T ht hb (by linarith [P.rate] : 0 ≤ 2*P.ρ+1) hl hu
  have hw := P.rep.unit hr (subexp T ht hu) hv hb hl
  filter_upwards [ha, hr, hw] with v ha hr hw
  exact ⟨(P.rep.analytic _ hr).comp ha.1, hw⟩

omit h hs in
lemma freezing_value [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (hs : ∀ A ≥ M, P.Safe A) (hi : r ≤ i) : L.FreezingOn M bg J i P.value := by
  refine FreezingOn.of_halo (G := P.value) (fun z _ => ?_) ?_
  · simp only [value, comp_apply, Q, View.Clock.high_lowerPoint _ hi]
  intro β m _ A B U p T ord K hA ho
  refine .of_forall fun e => ⟨|1|, ?_⟩
  filter_upwards [P.halo ho (hs A hA) hi e, (T.halo_large ord i e).eventually_ge_atTop 0] with v hv hu
  exact ⟨hv.1, hv.2.trans (jet_const_cost (le_add_of_nonneg_right hu) 1)⟩

end Reading
end Speissegger.Regular
