module

public import DisconnectedReturn.Fixed

@[expose] public section

/-!
# A necessary uniform depth bound for definable marked first returns

The endpoints determine the closed trace, even when they coincide.
On that trace either the horizontal velocity vanishes identically or
there are finitely many horizontal velocity zeros. Uniformity comes
from counting components of planar fibres of the marked relation.
-/

set_option autoImplicit false
noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge

namespace DulacOmin.Returns

/-- Use the analytic window to avoid any regularity assumption on the
given parametrization beyond the closed time interval. -/
private theorem horizontal_zeros {X : Plane → Plane} {H : Set Plane}
    {γ : ℝ → Plane} {t : ℝ} (h : Segment X H γ 0 t) (ha : ∀ x, AnalyticAt ℝ X x) :
    (∀ u ∈ Icc 0 t, (X (γ u)).1 = 0) ∨ {u ∈ Icc 0 t | (X (γ u)).1 = 0}.Finite := by
  have hr : ∀ u ∈ Icc 0 t, Transport.SolutionAt X γ u :=
    fun u hu => ⟨h.deriv u hu, ha _⟩
  obtain ⟨B⟩ := Transport.analytic_window (T := sourceAtoms) h.lt.le hr
  let f := fun u : ℝ => (X (B.flow (γ 0,u))).1
  have hf : AnalyticOnNhd ℝ f (Icc 0 t) := by
    intro u hu
    have hB := B.analytic (γ 0,u) ⟨B.base, hu.1, hu.2.trans B.more.le⟩
    exact analyticAt_fst.comp ((ha _).comp (hB.comp (analyticAt_const.prod analyticAt_id)))
  have he (u) (hu : u ∈ Icc 0 t) : (X (γ u)).1 = f u := by
    rw [B.agree B.base hr B.more.le hu]
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Icc with hz | hz
  · exact .inl (fun u hu => (he u hu).trans (hz hu))
  right
  have hf' : (Icc 0 t \ {u | f u ≠ 0}).Finite :=
    isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin hz
  exact hf'.subset (fun u hu => ⟨hu.1, fun hn => hn ((he u hu.1).symm.trans hu.2)⟩)

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {d : ℕ} {V : A × Plane → Plane} {W : Set (A × Plane)}

/-- Definability of the marked family forces uniform depth, also for closed
returns. The endpoint membership tests are part of the marked relation. -/
theorem depth_of_all_marks (hp : PolynomialFamily d V) (hv : DefMap sourceAtoms univ V)
    (hm : Definable sourceAtoms (markedReturns V W Wᶜ)) :
    ∃ n, ∀ a γ t, Segment (fun b => V (a,b)) (sliceAt W a)ᶜ γ 0 t →
      γ 0 ∈ sliceAt W a → γ t ∈ sliceAt W a →
      Bounded (fun b => V (a,b)) (sliceAt W a)ᶜ γ t n := by
  let S := {w : (A × Ends) × Plane | w ∈ markedReturns V W Wᶜ ∧ (V (w.1.1,w.2)).1 = 0}
  let p := DefMap.var (T := sourceAtoms) (X := (A × Ends) × Plane)
  have hS : Definable sourceAtoms S :=
    hm.inter (((p.fst.fst.pair p.snd).map hv).fst.test Definable.origin)
  obtain ⟨N, hN⟩ := family_bound source_tests hS
  refine ⟨2*(N+2), fun a γ t h h₀ ht => ?_⟩
  let X := fun b => V (a,b)
  have ha (z) : AnalyticAt ℝ X z := hp.analytic a z (mem_univ _)
  rcases horizontal_zeros h ha with hz | hz
  · intro u v hu huv hv'
    apply Leg.chain
    apply (h.restrict hu huv hv').leg false
    intro w hw hw'
    have htime := Icc_subset_Icc hu hv' hw
    exact h.regular _ htime (Prod.ext (hz _ htime) hw')
  let F := sliceAt S (a,γ 0,γ t)
  have hF (z) : z ∈ F ↔ z ∈ γ '' Icc 0 t ∧ (X z).1 = 0 := by
    constructor
    · intro hm'
      exact ⟨(h.marked_trace ha ht z).mp hm'.1.2.2, hm'.2⟩
    · rintro ⟨hmark, hzero⟩
      exact ⟨⟨h₀, ht, (h.marked_trace ha ht z).mpr hmark⟩, hzero⟩
  have hf : F.Finite := by
    apply (hz.image γ).subset
    intro z he
    obtain ⟨⟨u, hu, rfl⟩, he'⟩ := (hF z).mp he
    exact ⟨u, ⟨hu, he'⟩, rfl⟩
  have hc (x : Plane) : (connectedComponentIn F x).Subsingleton :=
    isPreconnected_connectedComponentIn.isDiscrete_iff_subsingleton.mp
      (hf.subset (connectedComponentIn_subset F x)).isDiscrete
  have hi := h.inj_open ha h₀ disjoint_compl_left
  have hcut := count_intersections hi (S := F) (fun x _ => (hc x).anti inter_subset_right)
  have hsub : {u ∈ Ioo 0 t | (X (γ u)).1 = 0} ⊆ {u ∈ Ioo 0 t | γ u ∈ F} :=
    fun u hu => ⟨hu.1, (hF _).mpr ⟨⟨u, Ioo_subset_Icc_self hu.1, rfl⟩, hu.2⟩⟩
  exact h.bounded_of_cuts (continuous_iff_continuousAt.mpr fun z => (ha z).continuousAt)
    ((encard_mono hsub).trans (hcut.trans (hN (a,γ 0,γ t))))

#print axioms depth_of_all_marks

end DulacOmin.Returns
