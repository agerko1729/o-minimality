module

public import DulacOmin.Theorems

@[expose] public section

/-!
# First returns with the field and target fixed

Fixing both allows arbitrary definable targets, including disconnected
ones. A single finite trajectory suffices to connect two of their
components. No choice of such trajectories in a family is required.
The allowed interior may still vary in any definable family.
-/

set_option autoImplicit false
noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge

namespace DulacOmin.Returns

section

variable {X : Plane → Plane} {H W : Set Plane} {γ δ : ℝ → Plane} {t s : ℝ}

/-- A first return is determined by its initial point. -/
theorem Segment.eq_of_start (h : Segment X Wᶜ γ 0 t) (k : Segment X Wᶜ δ 0 s)
    (ha : ∀ p, AnalyticAt ℝ X p) (ht : γ t ∈ W) (ks : δ s ∈ W)
    (hstart : γ 0 = δ 0) : t = s ∧ EqOn γ δ (Icc 0 t) := by
  -- The shorter of two unequal durations would give an interior hit of W.
  have agree : EqOn γ δ (Icc 0 (min t s)) :=
    GermFlow.Solution.unique
      (fun r hr => (show Transport.SolutionAt X γ r from
        ⟨h.deriv r ⟨hr.1, hr.2.trans (min_le_left t s)⟩, ha _⟩).lift)
      (fun r hr => (show Transport.SolutionAt X δ r from
        ⟨k.deriv r ⟨hr.1, hr.2.trans (min_le_right t s)⟩, ha _⟩).lift)
      hstart
  rcases lt_trichotomy t s with hts | rfl | hst
  · exact (k.inside t ⟨h.lt, hts⟩ (agree ⟨h.lt.le, le_min le_rfl hts.le⟩ ▸ ht)).elim
  · exact ⟨rfl, by simpa using agree⟩
  exact (h.inside s ⟨k.lt, hst⟩ ((agree ⟨k.lt.le, le_min hst.le le_rfl⟩).symm ▸ ks)).elim

/-- The mark test for a returning pair gives precisely the closed trace. -/
theorem Segment.marked_trace (h : Segment X Wᶜ γ 0 t)
    (ha : ∀ p, AnalyticAt ℝ X p) (ht : γ t ∈ W) (z : Plane) :
    Marked X Wᶜ (γ 0) (γ t) z ↔ z ∈ γ '' Icc 0 t := by
  constructor
  · rintro ⟨s, δ, k, h₀, h₁, u, hu, rfl⟩
    obtain ⟨rfl, he⟩ := k.eq_of_start h ha (h₁.symm ▸ ht) ht h₀
    exact ⟨u, hu, (he hu).symm⟩
  · exact fun hz => ⟨t, γ, h, rfl, rfl, hz⟩

/-- Two finite first returns through the same interior point coincide, even
when the starting section is disconnected and the return closes up. -/
theorem Segment.eq_of_overlap (h : Segment X Wᶜ γ 0 t) (k : Segment X Wᶜ δ 0 s)
    (ha : ∀ p, AnalyticAt ℝ X p) (h₀ : γ 0 ∈ W) (ht : γ t ∈ W)
    (k₀ : δ 0 ∈ W) (ks : δ s ∈ W) (hi : (γ '' Ioo 0 t ∩ δ '' Ioo 0 s).Nonempty) :
    t = s ∧ EqOn γ δ (Icc 0 t) := by
  obtain ⟨_, ⟨u, hu, rfl⟩, v, hv, he⟩ := hi
  -- Run both solutions backwards until the first of their two initial times.
  let Y := fun p : ℝ × Plane => -X p.2
  have back {β : ℝ → Plane} {a b : ℝ} (hb : Segment X Wᶜ β 0 b) (hab : a ≤ b)
      (r : ℝ) (hr : r ∈ Icc 0 a) : GermFlow.Solution Y 0 (fun z => β (a-z)) r := by
    have hd := hb.deriv (a-r) ⟨sub_nonneg.mpr hr.2, (sub_le_self _ hr.1).trans hab⟩
    refine ⟨?_, ((ha _).comp analyticAt_snd).neg⟩
    simpa [Y, Function.comp_def] using hd.scomp r ((hasDerivAt_id' r).const_sub a)
  have hb : γ (u - min u v) = δ (v - min u v) :=
    GermFlow.Solution.unique (fun r hr => back h hu.2.le r ⟨hr.1, hr.2.trans (min_le_left u v)⟩)
      (fun r hr => back k hv.2.le r ⟨hr.1, hr.2.trans (min_le_right u v)⟩)
      (by simpa using he.symm) (right_mem_Icc.mpr (le_min hu.1.le hv.1.le))
  have hstart : γ 0 = δ 0 := by
    rcases lt_trichotomy u v with huv | rfl | hvu
    · rw [min_eq_left huv.le, sub_self] at hb
      exact (k.inside (v-u) ⟨sub_pos.mpr huv, (sub_le_self _ hu.1.le).trans_lt hv.2⟩
        (hb ▸ h₀)).elim
    · simpa using hb
    rw [min_eq_right hvu.le, sub_self] at hb
    exact (h.inside (u-v) ⟨sub_pos.mpr hvu, (sub_le_self _ hv.1.le).trans_lt hu.2⟩
      (hb.symm ▸ k₀)).elim
  exact h.eq_of_start k ha ht ks hstart

/-- A fixed compact trajectory has a definable trace in both endpoint
conventions. Only its restriction to the time interval must solve the ODE. -/
theorem Segment.definable_images (h : Segment X H γ 0 t) (ha : ∀ p, AnalyticAt ℝ X p)
    {T : Set Atom} : Definable T (γ '' Icc 0 t) ∧ Definable T (γ '' Ioo 0 t) := by
  have hr : ∀ r ∈ Icc 0 t, Transport.SolutionAt X γ r :=
    fun r hi => ⟨h.deriv r hi, ha _⟩
  obtain ⟨A⟩ := Transport.analytic_window (T := T) h.lt.le hr
  have hc : Definable T (Icc 0 t) := Transport.interval_definable 0 t
  have ho : Definable T (Ioo 0 t) :=
    (Definable.positive).inter (DefMap.var.less (DefMap.const t))
  have hp : DefMap T (Icc 0 t) (fun r => (γ 0, r)) :=
    ((DefMap.const (γ 0)).pair DefMap.var).restrict hc (subset_univ _)
  have hd : DefMap T (Icc 0 t) γ :=
    (A.graph.comp hp (fun _ hi => ⟨A.base, hi.1, hi.2.trans A.more.le⟩)).congr
      (fun _ hi => (A.agree A.base hr A.more.le hi).symm)
  exact ⟨hd.image, (hd.restrict ho Ioo_subset_Icc_self).image⟩

end

variable {X : Plane → Plane} {W : Set Plane} {γ : ℝ → Plane} {t : ℝ}

/-- Removing a reference arc loses only the arc itself, with its
original endpoint order. This also covers periodic trajectories. -/
theorem marked_remove (κ : Segment X Wᶜ γ 0 t) (ha : ∀ p, AnalyticAt ℝ X p)
    (h₀ : γ 0 ∈ W) (ht : γ t ∈ W) {J : Set Plane} (hj : Disjoint J W)
    {x y z : Plane} (hx : x ∈ W) (hy : y ∈ W) :
    Marked X J x y z ↔ Marked X (J \ (γ '' Icc 0 t)) x y z ∨
      (x = γ 0 ∧ y = γ t ∧ z ∈ γ '' Icc 0 t ∧ γ '' Ioo 0 t ⊆ J) := by
  constructor
  · rintro ⟨s, δ, h, rfl, rfl, hz⟩
    have k : Segment X Wᶜ δ 0 s :=
      ⟨h.lt, h.deriv, h.regular, fun u hu => Set.disjoint_left.mp hj (h.inside u hu)⟩
    by_cases hi : (δ '' Ioo 0 s ∩ γ '' Ioo 0 t).Nonempty
    · obtain ⟨rfl, he⟩ := k.eq_of_overlap κ ha hx hy h₀ ht hi
      right
      refine ⟨he (left_mem_Icc.mpr h.lt.le), he (right_mem_Icc.mpr h.lt.le), ?_, ?_⟩
      · obtain ⟨u, hu, rfl⟩ := hz
        exact ⟨u, hu, (he hu).symm⟩
      · rintro _ ⟨u, hu, rfl⟩
        rw [← he (Ioo_subset_Icc_self hu)]
        exact h.inside u hu
    · left
      refine ⟨s, δ, ⟨h.lt, h.deriv, h.regular, ?_⟩, rfl, rfl, hz⟩
      intro u hu
      refine ⟨h.inside u hu, ?_⟩
      rintro ⟨v, hv, he⟩
      have hv₀ : 0 < v := lt_of_le_of_ne hv.1 (by
        rintro rfl
        exact k.inside u hu (he ▸ h₀))
      have hvt : v < t := lt_of_le_of_ne hv.2 (by
        rintro rfl
        exact k.inside u hu (he ▸ ht))
      exact hi ⟨δ u, ⟨u, hu, rfl⟩, v, ⟨hv₀, hvt⟩, he⟩
  · rintro (⟨s, δ, h, hs, he, hz⟩ | ⟨rfl, rfl, hz, hj'⟩)
    · exact ⟨s, δ, ⟨h.lt, h.deriv, h.regular, fun u hu => (h.inside u hu).1⟩, hs, he, hz⟩
    · exact ⟨t, γ, ⟨κ.lt, κ.deriv, κ.regular, fun u hu => hj' ⟨u, hu, rfl⟩⟩, rfl, rfl, hz⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {H : Set (A × Plane)} {T : Set Atom} {d : ℕ}

/-- Only the allowed interior varies with the parameter. -/
private def between (X : Plane → Plane) (H : Set (A × Plane)) (U S : Set Plane) :
    Set ((A × Ends) × Plane) :=
  {w | w.1.2.1 ∈ U ∧ w.1.2.2 ∈ S ∧ Marked X (sliceAt H w.1.1) w.1.2.1 w.1.2.2 w.2}

/-- A reference arc can be selected before considering the varying
interior, even if that arc is never allowed. -/
private theorem between_definable (hc : Common T) (c : Connector.Data d)
    (hh : Definable T H) (hd : ∀ a, Disjoint (sliceAt H a) W)
    {U S : Set Plane} (hu : Definable T U) (hs : Definable T S)
    (huW : U ⊆ W) (hsW : S ⊆ W) (huC : IsPreconnected U) (hsC : IsPreconnected S) :
    Definable T (between (Connector.system c) H U S) := by
  let X := Connector.system c
  let V := fun w : A × Plane => X w.2
  let p := DefMap.var (T := T) (X := A × Plane)
  have hv : DefMap T univ V := ((DefMap.const c).pair p.snd).map (coefficientField_definable d)
  have hp : PolynomialFamily d V := fun _ => ⟨c, rfl⟩
  have ha (z : Plane) : AnalyticAt ℝ X z :=
    ((analytic_coefficientField d) (c, z) (mem_univ _)).comp (analyticAt_const.prod analyticAt_id)
  change Definable T (between X H U S)
  by_cases existsArc : ∃ t γ, Segment X Wᶜ γ 0 t ∧ γ 0 ∈ U ∧ γ t ∈ S
  swap
  · have he : between X H U S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro w ⟨hx, hy, t, γ, h, h₀, h₁, _⟩
      exact existsArc ⟨t, γ, ⟨h.lt, h.deriv, h.regular,
        fun u hu' => Set.disjoint_left.mp (hd _) (h.inside u hu')⟩, h₀.symm ▸ hx, h₁.symm ▸ hy⟩
    rw [he]
    exact Definable.empty
  obtain ⟨t, γ, κ, h₀, ht⟩ := existsArc
  let K := γ '' Icc 0 t
  let O := γ '' Ioo 0 t
  obtain ⟨hK, hO⟩ := κ.definable_images ha (T := T)
  have hKc : IsPreconnected K :=
    isPreconnected_Icc.image γ (fun u hu' => (κ.deriv u hu').continuousAt.continuousWithinAt)
  have hk₀ : γ 0 ∈ K := mem_image_of_mem _ (left_mem_Icc.mpr κ.lt.le)
  have hkt : γ t ∈ K := mem_image_of_mem _ (right_mem_Icc.mpr κ.lt.le)
  let E := {w : A × Plane | w.2 ∈ U ∪ K ∪ S}
  let B := {w : A × Plane | w ∈ H ∧ w.2 ∉ K}
  have he : Definable T E := p.snd.test ((hu.union hK).union hs)
  have hb : Definable T B := hh.inter (p.snd.test hK).compl
  have heC (a : A) : IsPreconnected (sliceAt E a) :=
    IsPreconnected.union (γ t) (.inr hkt) ht
      (IsPreconnected.union (γ 0) h₀ hk₀ huC hKc) hsC
  have heD (a : A) : Disjoint (sliceAt B a) (sliceAt E a) := by
    apply Set.disjoint_left.mpr
    rintro u ⟨hj, hk⟩ ((hu' | hk') | hs')
    · exact Set.disjoint_left.mp (hd a) hj (huW hu')
    · exact hk hk'
    · exact Set.disjoint_left.mp (hd a) hj (hsW hs')
  have hr := (hc.firstReturns hp hv he hb heC heD).2
  let q := DefMap.var (T := T) (X := (A × Ends) × Plane)
  have hsub : Definable T {a | O ⊆ sliceAt H a} := (Definable.imp (p.snd.test hO) hh).every
  let R := {w : (A × Ends) × Plane | w.1.2.1 = γ 0 ∧ w.1.2.2 = γ t ∧
    w.2 ∈ K ∧ O ⊆ sliceAt H w.1.1}
  have hR : Definable T R :=
    (plane_eq q.fst.snd.fst (DefMap.const (γ 0))).inter
      ((plane_eq q.fst.snd.snd (DefMap.const (γ t))).inter
        ((q.snd.test hK).inter (q.fst.fst.test hsub)))
  have hEq : between X H U S =
      {w | w.1.2.1 ∈ U ∧ w.1.2.2 ∈ S ∧ (w ∈ markedReturns V E B ∨ w ∈ R)} := by
    ext w
    apply and_congr_right
    intro hx
    apply and_congr_right
    intro hy
    have h := marked_remove κ ha (huW h₀) (hsW ht) (hd w.1.1) (huW hx) (hsW hy) (z := w.2)
    constructor
    · intro h'
      rcases h.mp h' with h' | h'
      · exact .inl ⟨.inl (.inl hx), .inr hy, h'⟩
      · exact .inr h'
    · rintro (h' | h')
      · exact h.mpr (.inl h'.2.2)
      · exact h.mpr (.inr h')
  rw [hEq]
  exact (q.fst.snd.fst.test hu).inter ((q.fst.snd.snd.test hs).inter (hr.union hR))

/-- The field and target are fixed. All parameters of the allowed
interior and the endpoints and mark remain free. -/
def FixedPolynomialReturns : Prop :=
  ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {d : ℕ} (c : Connector.Data d) (W : Set Plane) (H : Set (A × Plane)),
    Definable sourceAtoms W → Definable sourceAtoms H →
    (∀ a, Disjoint (sliceAt H a) W) →
    let V := fun w : A × Plane => Connector.system c w.2
    let E := {w : A × Plane | w.2 ∈ W}
    Definable sourceAtoms (returns V E H) ∧ Definable sourceAtoms (markedReturns V E H)

/-- Proposition 7.4 for a fixed field and section, in the common expansion. -/
theorem fixed_polynomial_returns : FixedPolynomialReturns := by
  intro A _ _ _ d c W H hw hh hd V E
  let C := connectedComponentIn W '' W
  obtain ⟨hf, hdef⟩ := component_theorem source_tests hw
  have : Finite C := hf.to_subtype
  have props (U : C) : Definable sourceAtoms U.val ∧ U.val ⊆ W ∧ IsPreconnected U.val := by
    obtain ⟨x, hx, he⟩ := U.property
    rw [← he]
    exact ⟨hdef x hx, connectedComponentIn_subset W x, isPreconnected_connectedComponentIn⟩
  have hm : Definable sourceAtoms (markedReturns V E H) := by
    have he : markedReturns V E H =
        ⋃ U : C, ⋃ S : C, between (Connector.system c) H U.val S.val := by
      ext w
      simp only [mem_iUnion]
      constructor
      · rintro ⟨hx, hy, hz⟩
        exact ⟨⟨_, _, hx, rfl⟩, ⟨_, _, hy, rfl⟩, mem_connectedComponentIn hx, mem_connectedComponentIn hy, hz⟩
      · rintro ⟨U, S, hx, hy, hz⟩
        exact ⟨(props U).2.1 hx, (props S).2.1 hy, hz⟩
    rw [he]
    exact Definable.finite_iUnion fun U => Definable.finite_iUnion fun S =>
      between_definable common_expansion c hh hd (props U).1 (props S).1
        (props U).2.1 (props S).2.1 (props U).2.2 (props S).2.2
  exact ⟨returns_definable_of_marks hm, hm⟩

#print axioms fixed_polynomial_returns

end DulacOmin.Returns
