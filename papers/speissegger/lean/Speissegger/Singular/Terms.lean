module

public import Speissegger.Singular.Tie

@[expose] public section

/-! # A dominant term or a finite nonzero rescaled state -/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Singular
open Prepare

variable {α : Type} {n : ℕ} {U : Generic α}
  (a : Line α → Fin n → ℝ) (w : Point α → ℝ)

def term (i : Fin n) (x : Point α) := a (project x) i * w x ^ i.val

structure Dominant (U : Generic α) (j : Fin n) : Prop where
  nz : ∀ᶠ t in U.base, a t j ≠ 0
  small : ∀ i : Fin n, i ≠ j →
    Tendsto (fun x => term a w i x / term a w j x) U.tested (𝓝 0)

variable {a w}

theorem split_terms (ha : ∀ i, Factor U (fun t => a t i)) (hw : Track U w)
    (ht : Tendsto w U.tested (𝓝 0)) (hn : ∀ᶠ x in U.tested, w x ≠ 0) :
    a =ᶠ[U.base] 0 ∨ (∃ j, Dominant a w U j) ∨ OnScale U w := by
  classical
  rcases isEmpty_or_nonempty (Fin n) with hf | hf
  · exact .inl (.of_forall fun _ => Subsingleton.elim _ _)
  have hterm (i) : Track U (term a w i) := (ha i).trace.track.mul (tracked_pow hw _)
  obtain ⟨j,hj⟩ := maximal_index U.filter (fun x i => |term a w i x|)
  rcases (ha j).either with h0 | hj'
  · left
    have hh (i : Fin n) : (fun t => a t i) =ᶠ[U.base] 0 := by
      apply (ha i).lift_zero
      change ∀ᶠ x in U.filter, a (project x) i = 0
      filter_upwards [hj,hn.filter_mono U.tested_le,
        (U.from_base.eventually h0).filter_mono U.tested_le] with x hx he ho
      have hh := hx i
      simp only [term,ho,Pi.zero_apply,zero_mul,abs_zero,abs_nonpos_iff,mul_eq_zero] at hh
      exact hh.resolve_right (pow_ne_zero _ he)
    exact (eventually_all.mpr hh).mono fun _ h => funext h
  right
  have hh (i) := tracked_divided (hterm j) (hterm i) (hj.mono fun x h => h i)
  choose l hl using hh
  by_cases hc : ∀ i, i ≠ j → l i = 0
  · exact .inl ⟨j,hj',fun i hi => by rw [← hc i hi]; exact hl i⟩
  right
  push Not at hc
  obtain ⟨i,hij,hn'⟩ := hc
  rcases lt_or_gt_of_ne hij with h | h
  · exact tie (ha j) (ha i) hw ht hn h (inv_ne_zero hn')
      (by simpa only [inv_div,term] using (hl i).inv₀ hn')
  exact tie (ha i) (ha j) hw ht hn h hn' (hl i)

theorem term_ratio (i j : Fin n) (x : Point α) (hw : w x ≠ 0) :
    term a w i x / term a w j x =
      (a (project x) i / a (project x) j) * w x ^ ((i.val:ℤ) - (j.val:ℤ)) := by
  simp only [term,mul_div_mul_comm,zpow_sub₀ hw,zpow_natCast]

end Speissegger.Singular
