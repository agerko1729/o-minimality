module

public import Speissegger.Answer.TimeEnds

/-! # The image interval of a strictly increasing time change -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


variable {a b : Option ℝ} {φ : ℝ → ℝ}

lemma times_open (a b : Option ℝ) : IsOpen (times a b) := by
  have hl : IsOpen (a.elim univ Ioi) := by cases a <;> first | exact isOpen_univ | exact isOpen_Ioi
  have hr : IsOpen (b.elim univ Iio) := by cases b <;> first | exact isOpen_univ | exact isOpen_Iio
  exact hl.inter hr

lemma below_time {t l : ℝ} (ht : t ∈ times a b) (h : l < t) :
    ∃ u ∈ times a b, l < u ∧ u < t :=
  Filter.nonempty_of_mem (inter_mem (nhdsWithin_le_nhds ((times_open a b).mem_nhds ht))
    (Ioo_mem_nhdsLT h))

lemma above_time {t r : ℝ} (ht : t ∈ times a b) (h : t < r) :
    ∃ u ∈ times a b, t < u ∧ u < r :=
  Filter.nonempty_of_mem (inter_mem (nhdsWithin_le_nhds ((times_open a b).mem_nhds ht))
    (Ioo_mem_nhdsGT h))

lemma lower_bound {S : Set ℝ} (hs : S.Nonempty) :
    ∃ a : Option ℝ, ∀ x, x ∈ a.elim univ Ioi ↔ ∃ y ∈ S, y < x := by
  by_cases hb : BddBelow S
  · refine ⟨some (sInf S),fun x => ⟨exists_lt_of_csInf_lt hs,?_⟩⟩
    rintro ⟨y,hy,h⟩
    exact (csInf_le hb hy).trans_lt h
  exact ⟨none,fun x => ⟨fun _ => not_bddBelow_iff.mp hb x,fun _ => mem_univ _⟩⟩

lemma upper_bound {S : Set ℝ} (hs : S.Nonempty) :
    ∃ b : Option ℝ, ∀ x, x ∈ b.elim univ Iio ↔ ∃ y ∈ S, x < y := by
  by_cases hb : BddAbove S
  · refine ⟨some (sSup S),fun x => ⟨exists_lt_of_lt_csSup hs,?_⟩⟩
    rintro ⟨y,hy,h⟩
    exact h.trans_le (le_csSup hb hy)
  exact ⟨none,fun x => ⟨fun _ => not_bddAbove_iff.mp hb x,fun _ => mem_univ _⟩⟩

theorem clock_image (hi : (times a b).Nonempty) (hm : StrictMonoOn φ (times a b))
    (hc : ContinuousOn φ (times a b)) : ∃ c d, φ '' times a b = times c d := by
  have hs := hi.image φ
  obtain ⟨c,hl⟩ := lower_bound hs
  obtain ⟨d,hr⟩ := upper_bound hs
  have ho := ((times_ordered a b).isPreconnected.image _ hc).ordConnected
  refine ⟨c,d,?_⟩
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨u,hu,_,hu'⟩ := below_time ht (sub_one_lt t)
    obtain ⟨v,hv,hv',_⟩ := above_time ht (lt_add_one t)
    exact ⟨(hl _).mpr ⟨φ u,mem_image_of_mem _ hu,hm hu ht hu'⟩,
      (hr _).mpr ⟨φ v,mem_image_of_mem _ hv,hm ht hv hv'⟩⟩
  intro h
  obtain ⟨y,hy,hy'⟩ := (hl _).mp h.1
  obtain ⟨z,hz,hz'⟩ := (hr _).mp h.2
  exact ho.out hy hz ⟨hy'.le,hz'.le⟩

end Speissegger.Question
