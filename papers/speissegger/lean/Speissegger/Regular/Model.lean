module

public import Speissegger.Regular.Geometry

/-!
# A polynomial-exponential germ on an affine clock

The buffer threshold does not depend on the degree or the index of a
polynomial. The leading and all active slower nodes are dependent.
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

structure Reading (V : L.View bg J r) where
  D : V.Clock
  ρ : ℝ
  rate : 0 < ρ
  s : Series
  R : ℝ
  k : ℕ
  G : ℂ → ℂ
  rep : s.Represents R k G

namespace Reading
variable (P : Reading V)

def Q := P.D.high r P.ρ

def value := P.G ∘ P.Q

def row (j : ℕ) (x : Point n Y) :=
  (P.s.coeff j).eval (P.Q x) * Complex.exp (-(P.s.rate j : ℂ) * P.D.low r x)

def S := P.s.spectrum P.rate

def Safe (A : ℝ) := 0 < A ∧ P.D.mass / A < P.ρ / 2 ∧
  ∀ j, Buffers A (extend (prev r).isLt (V.move j))

lemma safe : ∀ᶠ A in atTop, P.Safe A := by
  have h := eventually_all.mpr fun j => eventually_buffers (extend (prev r).isLt (V.move j))
  filter_upwards [eventually_gt_atTop (0:ℝ), h,
    eventually_gt_atTop (P.D.mass / (P.ρ/2))] with A hA h hd
  rw [div_lt_iff₀ (half_pos P.rate)] at hd
  exact ⟨hA, (div_lt_iff₀ hA).mpr (by rwa [mul_comm]), h⟩

lemma row_identity (j : ℕ) (x : Point n Y) :
    P.s.term j (P.Q x) = Expansion.weight (coord r) (-P.S.rate j) x * P.row j x := by
  unfold Series.term Expansion.weight S Series.spectrum row
  simp only [Complex.ofReal_neg, Complex.ofReal_mul]
  have he : -(P.s.rate j : ℂ) * P.Q x =
      -((P.s.rate j : ℂ) * P.ρ) * coord r x + -(P.s.rate j : ℂ) * P.D.low r x := by
    unfold Q View.Clock.high coord
    ring
  rw [he, Complex.exp_add]
  ring

lemma row_read [l.NeBot] (j : ℕ) : V.book.Reads J {x | V.Good x} (P.row j) := by
  have hq : V.book.Reads J {x | V.Good x} P.Q :=
    P.D.read (fun _ h => h) V.dep le_rfl
  have hp (p : Polynomial ℂ) : V.book.Reads J {x | V.Good x} (fun x => p.eval (P.Q x)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add]
      exact hp.add hq
    | monomial u a =>
      simp only [Polynomial.eval_monomial]
      exact (Catalogue.Reads.const a).mul (hq.pow u)
  exact (hp _).mul (P.D.exponential _)

variable [m.NeBot] (h : T.Inputs bg J K ord) (hs : P.Safe A)
include h

lemma upper : ∀ᶠ x in T.points 0 (T.zone r),
    ‖T.eval ord P.Q x‖ ≤ 2 * P.ρ * T.modulus r x := by
  obtain ⟨C,hC⟩ := P.D.bounded (s := r) h
  exact (T.action_shape P.D.c P.rate (T.sectors 0 r) hC).mono fun _ hu => hu.2

lemma growth : Expansion.Subexponential (T.points 0 (T.zone r)) (T.re r) (T.eval ord P.Q) :=
  T.major_growth le_rfl (P.upper h)

include hs

lemma lower : ∀ᶠ x in T.points 0 (T.zone r), P.ρ / 2 * T.re r x ≤ (T.eval ord P.Q x).re :=
  P.D.high_lower h hs.1 hs.2.1

lemma zone_region : ∀ᶠ x in T.points 0 (T.zone r), T.eval ord P.Q x ∈ region P.R P.k :=
  inside T tendsto_id (half_pos P.rate) (mul_nonneg zero_le_two P.rate.le) (P.lower h hs) (P.upper h)

lemma unit : ∀ᶠ x in T.points 0 (T.zone r), ‖T.eval ord P.value x‖ ≤ 1 :=
  P.rep.unit (P.zone_region h hs) (P.growth h) (T.re_large r 0) (half_pos P.rate) (P.lower h hs)

lemma estimate {j : ℕ} {d : ℝ} (hd : d < P.s.rate j * (P.ρ/2)) :
    Expansion.Estimate (T.points 0 (T.zone r)) (T.re r)
      (fun x => T.eval ord P.value x - P.s.trunc j (T.eval ord P.Q x)) d :=
  P.rep.remainder (P.zone_region h hs) (P.growth h) (T.re_large r 0)
    (half_pos P.rate) (P.lower h hs) hd

lemma near : Tendsto (T.eval ord P.value) (T.points 0 (T.zone r)) (𝓝 0) := by
  have hp := mul_pos P.s.positive (half_pos P.rate)
  have he := P.estimate h hs (half_lt_self hp)
  simp only [Series.trunc, Finset.range_zero, Finset.sum_empty, sub_zero] at he
  have hd : Expansion.Decays _ _ _ := ⟨_, half_pos hp, he⟩
  exact hd.tendsto (T.re_large r 0)

end Reading
end Speissegger.Regular
