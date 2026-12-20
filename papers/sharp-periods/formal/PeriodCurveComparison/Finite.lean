module

public import PeriodCurveComparison.Definable
public import Mathlib.Analysis.Complex.OpenMapping

@[expose] public section

/-!
# Discrete fibers of a definable holomorphic function
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

open Boxes SharpLN.LN
variable {s : Finset ℂ} {f : ℂ → ℂ}

theorem connected (s : Finset ℂ) : IsPreconnected (line s) :=
  (s.finite_toSet.countable.isConnected_compl_of_one_lt_rank
    (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num)).isPreconnected

theorem finite_discrete {n : ℕ} {X : Set (RealSpace n)}
    (h : Converse.Def Leaves X) (d : IsDiscrete X) : X.Finite := by
  obtain ⟨B,G,hg⟩ := ((Common.in_box_iff Leaves).mpr (fun _ _ h => h)).sharp
  obtain ⟨F,D,hd⟩ := (hg.exhaustive _ _).mpr h
  have hc := hg.structureTheorem.components _ _ _ _ hd
  have : Finite (ConnectedComponents X) := ENat.card_lt_top.mp (lt_of_le_of_lt hc (ENat.natCast_lt_top _))
  have := d.to_subtype
  apply finite_coe_iff.mp
  apply Finite.of_injective (ConnectedComponents.mk : X → ConnectedComponents X)
  intro x y he
  simpa only [connectedComponent_eq_singleton,singleton_eq_singleton_iff] using
    ConnectedComponents.coe_eq_coe.mp he

theorem finite_level (h : Converse.Def Leaves (Graph s f)) (ha : AnalyticOnNhd ℂ f (line s))
    (hc : ¬∃ w, ∀ z ∈ line s, f z = w) (c : ℂ) : (fiber s f c).Finite := by
  have hd : IsDiscrete (fiber s f c) := by
    apply isDiscrete_iff_nhdsNE.mpr
    intro z hz
    rcases (ha z hz.1).eventually_eq_or_eventually_ne (analyticAt_const (v := c)) with he | he
    · exact (hc ⟨c,fun _ hx => ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (connected s) hz.1 he hx⟩).elim
    apply Filter.empty_mem_iff_bot.mp
    exact Filter.mem_inf_principal.mpr (he.mono fun _ hx h => hx h.2)
  exact Set.Finite.of_injOn (f := plane) (fun x hx => by simpa using hx) plane_inj.injOn
    (finite_discrete (level h c) (hd.preimage continuous_number.continuousOn
      (LeftInverse.injective plane_number)))

end SharpPeriods.CurveComparison
