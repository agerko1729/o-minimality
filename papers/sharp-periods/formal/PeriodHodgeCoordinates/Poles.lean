module

public import PeriodHodgeCoordinates.Continuity

@[expose] public section

/-!
# Definable meromorphic functions on a punctured line are rational
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalSections (D cnumber cplane)
open AffineRings (CPoly)
open CurveComparison SharpLN.LN Boxes Volumes
variable {n : ℕ} {s : Finset ℂ} {f : ℂ → ℂ}

theorem finite_bad (h : Converse.Def Leaves (Graph s f)) (hm : ∀ z ∉ s,MeromorphicAt f z) :
    (bad s f).Finite := by
  have hd : IsDiscrete (bad s f) := by
    refine isDiscrete_iff_nhdsNE.mpr fun z hz => Filter.empty_mem_iff_bot.mp ?_
    exact Filter.mem_inf_principal.mpr ((hm z hz.1).eventually_analyticAt.mono fun _ he ht =>
      ht.2 he.continuousAt)
  exact Set.Finite.of_injOn (f := plane) (fun x hx => by simpa using hx) plane_inj.injOn
    (finite_discrete (defined_bad h) (hd.preimage continuous_number.continuousOn
      (LeftInverse.injective plane_number)))

theorem restrict_graph (h : Converse.Def Leaves (Graph s f)) {t : Finset ℂ} (ht : s ⊆ t) :
    Converse.Def Leaves (Graph t f) := by
  have hd (i : t) := (D.signs ((cnumber.copy (Copy.right 2 2)).eqv (CPoly.const i.val))).neg
  refine D.iff' (h.inter (Converse.Def.all hd)) fun x => ?_
  change (_ ∉ s ∧ _) ∧ (∀ i : t,number (suffix x) ≠ i.val) ↔ _ ∉ t ∧ _
  exact ⟨fun a => ⟨fun he => a.2 ⟨_,he⟩ rfl,a.1.2⟩,
    fun a => ⟨⟨fun he => a.1 (ht he),a.2⟩,fun i he => a.1 (he.symm ▸ i.prop)⟩⟩

theorem line (h : Converse.Def Leaves (Graph s f)) (hm : ∀ z ∉ s,MeromorphicAt f z) :
    ∃ p q : Polynomial ℂ,q ≠ 0 ∧ ∀ z,q.eval z * f z = p.eval z := by
  let t := s ∪ (finite_bad h hm).toFinset
  have hi : s ⊆ t := Finset.subset_union_left
  have ha (z) (hz : z ∉ t) : AnalyticAt ℂ f z := by
    have hs : z ∉ s := fun h => hz (hi h)
    have hc : ContinuousAt f z := by
      by_contra! he
      exact hz (Finset.mem_union_right s ((finite_bad h hm).mem_toFinset.mpr ⟨hs,he⟩))
    exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      ((hm z hs).eventually_analyticAt.mono fun _ hy => hy.differentiableAt) hc
  obtain ⟨p,q,hq⟩ := regular_of_definable (restrict_graph h hi) ha
  obtain ⟨y,hy⟩ := t.exists_notMem
  have hn : q ≠ 0 := fun he => (hq y hy).1 (by rw [he,Polynomial.eval_zero])
  let b := ∏ z ∈ t, (Polynomial.X - Polynomial.C z)
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z _ => Polynomial.X_sub_C_ne_zero z
  refine ⟨b*p,b*q,mul_ne_zero hb hn,fun z => ?_⟩
  rw [Polynomial.eval_mul,Polynomial.eval_mul,mul_assoc]
  by_cases hz : z ∈ t
  · have he : b.eval z = 0 := by
      rw [show b = _ from rfl,Polynomial.eval_prod]
      exact Finset.prod_eq_zero hz (by simp)
    rw [he,zero_mul,zero_mul]
  rw [mul_comm (q.eval z),(eq_div_iff (hq z hz).1).mp (hq z hz).2]

end SharpPeriods.HodgeCoordinates
