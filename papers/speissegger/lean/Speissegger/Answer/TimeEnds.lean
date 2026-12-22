module

public import Speissegger.QuestionLeaves
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Order.IntermediateValue

/-! # Connected bases at either end of an open time interval -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


variable {a b : Option ℝ} {t : ℝ} {U : Set ℝ}

instance (a : Option ℝ) : NeBot (leftEnd a) := by cases a <;> dsimp only [leftEnd,Option.elim] <;> infer_instance
instance (b : Option ℝ) : NeBot (rightEnd b) := by cases b <;> dsimp only [rightEnd,Option.elim] <;> infer_instance

lemma times_ordered (a b : Option ℝ) : (times a b).OrdConnected := by
  cases a <;> cases b <;> dsimp only [times,Option.elim] <;> infer_instance

lemma before_sub (ht : t ∈ times a b) : times a (some t) ⊆ times a b := by
  intro x hx
  refine ⟨hx.1,?_⟩
  cases b with
  | none => exact mem_univ _
  | some b => exact lt_trans (show x < t from hx.2) ht.2

lemma after_sub (ht : t ∈ times a b) : times (some t) b ⊆ times a b := by
  intro x hx
  refine ⟨?_,hx.2⟩
  cases a with
  | none => exact mem_univ _
  | some a => exact lt_trans (show a < t from ht.1) hx.1

lemma left_before (ht : t ∈ times a b) : times a (some t) ∈ leftEnd a := by
  cases a with
  | none => exact inter_mem univ_mem (eventually_lt_atBot t)
  | some a => exact Ioo_mem_nhdsGT (show a < t from ht.1)

lemma right_after (ht : t ∈ times a b) : times (some t) b ∈ rightEnd b := by
  cases b with
  | none => exact inter_mem (eventually_gt_atTop t) univ_mem
  | some b => exact Ioo_mem_nhdsLT (show t < b from ht.2)

lemma left_times (h : (times a b).Nonempty) : times a b ∈ leftEnd a :=
  mem_of_superset (left_before h.choose_spec) (before_sub h.choose_spec)

lemma right_times (h : (times a b).Nonempty) : times a b ∈ rightEnd b :=
  mem_of_superset (right_after h.choose_spec) (after_sub h.choose_spec)

lemma left_tail (h : (times a b).Nonempty) (hU : U ∈ leftEnd a) :
    ∃ t ∈ times a b, times a (some t) ⊆ U := by
  have hi : ∀ᶠ t in leftEnd a, t ∈ times a b := left_times h
  cases a with
  | none =>
    obtain ⟨s,hs⟩ := eventually_atBot.mp hU
    obtain ⟨t,ht,ht'⟩ := (hi.and (eventually_lt_atBot s)).exists
    exact ⟨t,ht,fun x hx => hs x ((show x < t from hx.2).trans ht').le⟩
  | some a =>
    obtain ⟨s,hs,hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
    obtain ⟨t,ht,ht'⟩ := (hi.and (Ioo_mem_nhdsGT hs)).exists
    exact ⟨t,ht,fun x hx => hv ⟨hx.1,(show x < t from hx.2).trans ht'.2⟩⟩

lemma right_tail (h : (times a b).Nonempty) (hU : U ∈ rightEnd b) :
    ∃ t ∈ times a b, times (some t) b ⊆ U := by
  have hi : ∀ᶠ t in rightEnd b, t ∈ times a b := right_times h
  cases b with
  | none =>
    obtain ⟨s,hs⟩ := eventually_atTop.mp hU
    obtain ⟨t,ht,ht'⟩ := (hi.and (eventually_gt_atTop s)).exists
    exact ⟨t,ht,fun x hx => hs x (ht'.trans (show t < x from hx.1)).le⟩
  | some b =>
    obtain ⟨s,hs,hv⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
    obtain ⟨t,ht,ht'⟩ := (hi.and (Ioo_mem_nhdsLT hs)).exists
    exact ⟨t,ht,fun x hx => hv ⟨(show s < t from ht'.1).trans hx.1,hx.2⟩⟩

structure Endpoint (I : Set ℝ) (l : Filter ℝ) : Prop where
  inside : I ∈ l
  basis : ∀ U ∈ l, ∃ V ∈ l, V ⊆ U ∩ I ∧ IsPreconnected V
  avoids : ∀ x ∈ I, ∃ V, IsOpen V ∧ x ∈ V ∧ Vᶜ ∈ l

lemma left_endpoint (h : (times a b).Nonempty) : Endpoint (times a b) (leftEnd a) where
  inside := left_times h
  basis U hU := by
    obtain ⟨t,ht,hs⟩ := left_tail h hU
    exact ⟨_,left_before ht,subset_inter hs (before_sub ht),(times_ordered _ _).isPreconnected⟩
  avoids x hx := by
    obtain ⟨s,hs⟩ := Filter.nonempty_of_mem (left_before hx)
    refine ⟨Ioi s,isOpen_Ioi,hs.2,mem_of_superset (left_before (before_sub hx hs)) ?_⟩
    exact fun t ht => not_lt.mpr (show t < s from ht.2).le

lemma right_endpoint (h : (times a b).Nonempty) : Endpoint (times a b) (rightEnd b) where
  inside := right_times h
  basis U hU := by
    obtain ⟨t,ht,hs⟩ := right_tail h hU
    exact ⟨_,right_after ht,subset_inter hs (after_sub ht),(times_ordered _ _).isPreconnected⟩
  avoids x hx := by
    obtain ⟨s,hs⟩ := Filter.nonempty_of_mem (right_after hx)
    refine ⟨Iio s,isOpen_Iio,hs.1,mem_of_superset (right_after (after_sub hx hs)) ?_⟩
    exact fun t ht => not_lt.mpr (show s < t from ht.1).le

end Speissegger.Question
