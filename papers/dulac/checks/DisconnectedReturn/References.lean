module

public import DisconnectedReturn.Interiors
public import DisconnectedReturn.Necessity

@[expose] public section

/-!
# One reference trajectory per pair of components

Try every pair of ends. A bounded chain gives a definable set of possible
marks. For a correct reference this set is its whole trace. A wrong trial
can only exclude returns, as the allowed interior is reduced. Taking a
component of the enlarged target ensures it is preconnected for every trial.
-/

set_option autoImplicit false
noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge

namespace DulacOmin.Returns

/-- An unrestricted first return across components requires at least one
bounded reference between those components, in either orientation. Depth
counts binary concatenations of coordinate-monotone legs. -/
def HasReferences (X : Plane → Plane) (W : Set Plane) (n : ℕ) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, y ∉ connectedComponentIn W x → Travel X Wᶜ x y →
    ∃ t γ, Segment X Wᶜ γ 0 t ∧ Bounded X Wᶜ γ t n ∧ γ 0 ≠ γ t ∧
      ((γ 0 ∈ connectedComponentIn W x ∧ γ t ∈ connectedComponentIn W y) ∨
       (γ 0 ∈ connectedComponentIn W y ∧ γ t ∈ connectedComponentIn W x))

def UniformReferences {A : Type} (V : A × Plane → Plane) (W : Set (A × Plane)) : Prop :=
  ∃ n, ∀ a, HasReferences (fun z => V (a,z)) (sliceAt W a) n

/-- The diagonal trial has empty trace, allowing direct use of the original
target component. Other trials use only bounded chains. -/
private def trial (X : Plane → Plane) (W : Set Plane) (n : ℕ) (r : Ends) : Set Plane :=
  {z | r.1 ≠ r.2 ∧ (((z = r.1 ∨ z = r.2) ∧ Chain X Wᶜ n r.1 r.2) ∨
      (z ∈ Wᶜ ∧ Chain X Wᶜ n r.1 z ∧ Chain X Wᶜ n z r.2))}

variable {X : Plane → Plane} {W : Set Plane} {n : ℕ}

private theorem trial_mark {r : Ends} {z : Plane} (hz : z ∈ trial X W n r) :
    Marked X Wᶜ r.1 r.2 z := by
  rcases hz.2 with ⟨rfl | rfl, h⟩ | ⟨hz, h, k⟩
  · exact h.travel.first
  · exact h.travel.last
  exact h.travel.paste k.travel hz

private theorem trial_trace {γ : ℝ → Plane} {t : ℝ} (h : Segment X Wᶜ γ 0 t)
    (ha : ∀ z, AnalyticAt ℝ X z) (ht : γ t ∈ W)
    (hne : γ 0 ≠ γ t) (hb : Bounded X Wᶜ γ t n) :
    trial X W n (γ 0, γ t) = γ '' Icc 0 t := by
  ext z
  constructor
  · exact fun hz => (h.marked_trace ha ht z).mp (trial_mark hz)
  rintro ⟨u, ⟨h₀, h₁⟩, rfl⟩
  refine ⟨hne, ?_⟩
  rcases h₀.eq_or_lt with rfl | hl
  · exact .inl ⟨.inl rfl, hb 0 t le_rfl h.lt le_rfl⟩
  rcases h₁.eq_or_lt with rfl | hr
  · exact .inl ⟨.inr rfl, hb 0 _ le_rfl h.lt le_rfl⟩
  exact .inr ⟨h.inside u ⟨hl, hr⟩, hb 0 u le_rfl hl hr.le, hb u t hl.le hr le_rfl⟩

/-- Both components lie in the component of the enlarged set through the
reference start. The starting component may be either one. -/
private theorem linked {x y p q : Plane} {K : Set Plane}
    (hx : x ∈ W) (hy : y ∈ W) (hc : IsPreconnected K) (hp : p ∈ K) (hq : q ∈ K)
    (h₀ : p ∈ connectedComponentIn W x) (h₁ : q ∈ connectedComponentIn W y) :
    x ∈ connectedComponentIn (W ∪ K) p ∧ y ∈ connectedComponentIn (W ∪ K) p := by
  let E := connectedComponentIn W x ∪ K ∪ connectedComponentIn W y
  have he : IsPreconnected E :=
    IsPreconnected.union q (.inr hq) h₁
      (IsPreconnected.union p h₀ hp isPreconnected_connectedComponentIn hc)
      isPreconnected_connectedComponentIn
  have hs : E ⊆ W ∪ K := by
    rintro _ ((hz | hz) | hz)
    · exact .inl (connectedComponentIn_subset _ _ hz)
    · exact .inr hz
    · exact .inl (connectedComponentIn_subset _ _ hz)
  have hi := he.subset_connectedComponentIn (show p ∈ E from .inl (.inr hp)) hs
  exact ⟨hi (.inl (.inl (mem_connectedComponentIn hx))), hi (.inr (mem_connectedComponentIn hy))⟩

private theorem search {x y z : Plane} (ha : ∀ z, AnalyticAt ℝ X z)
    (hb : HasReferences X W n) (hx : x ∈ W) (hy : y ∈ W) :
    Marked X Wᶜ x y z ↔ z ∈ trial X W n (x,y) ∨ ∃ r : Ends,
      let K := trial X W n r
      let E := connectedComponentIn (W ∪ K) r.1
      x ∈ E ∧ y ∈ E ∧ Marked X (Wᶜ \ K) x y z := by
  constructor
  · intro hm
    by_cases same : y ∈ connectedComponentIn W x
    · right
      refine ⟨(x,x), ?_⟩
      have he : trial X W n (x,x) = ∅ := by ext u; simp [trial]
      simpa only [he, union_empty, sdiff_empty] using
        (show x ∈ connectedComponentIn W x ∧ y ∈ connectedComponentIn W x ∧
          Marked X Wᶜ x y z from ⟨mem_connectedComponentIn hx, same, hm⟩)
    obtain ⟨t, γ, h, hk, hne, ends⟩ := hb x hx y hy same hm.travel
    have hp : γ 0 ∈ W := ends.elim (fun e => connectedComponentIn_subset _ _ e.1)
      (fun e => connectedComponentIn_subset _ _ e.1)
    have hq : γ t ∈ W := ends.elim (fun e => connectedComponentIn_subset _ _ e.2)
      (fun e => connectedComponentIn_subset _ _ e.2)
    let K := γ '' Icc 0 t
    have he := trial_trace h ha hq hne hk
    rcases (marked_remove h ha hp hq disjoint_compl_left hx hy).mp hm with h' | ⟨rfl, rfl, hz, _⟩
    · have hc : IsPreconnected K :=
        isPreconnected_Icc.image γ (fun u hu => (h.deriv u hu).continuousAt.continuousWithinAt)
      have hk₀ : γ 0 ∈ K := mem_image_of_mem _ (left_mem_Icc.mpr h.lt.le)
      have hkt : γ t ∈ K := mem_image_of_mem _ (right_mem_Icc.mpr h.lt.le)
      right
      refine ⟨(γ 0, γ t), ?_⟩
      dsimp only
      rw [he]
      rcases ends with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · obtain ⟨hu, hv⟩ := linked hx hy hc hk₀ hkt h₀ h₁
        exact ⟨hu, hv, h'⟩
      · obtain ⟨hv, hu⟩ := linked hy hx hc hk₀ hkt h₀ h₁
        exact ⟨hu, hv, h'⟩
    · left
      rw [he]
      exact hz
  · rintro (hz | ⟨r, _, _, t, γ, h, h₀, ht, hz⟩)
    · exact trial_mark hz
    exact ⟨t, γ, ⟨h.lt, h.deriv, h.regular, fun u hu => (h.inside u hu).1⟩, h₀, ht, hz⟩

section

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {d : ℕ} {V : A × Plane → Plane} {W' : Set (A × Plane)}

/-- Sufficiency. All trial endpoints are real parameters, which can be
projected out after the connected-target theorem is applied. -/
theorem marked_of_references (hp : PolynomialFamily d V) (hv : DefMap sourceAtoms univ V)
    (hw : Definable sourceAtoms W') (hb : UniformReferences V W') :
    Definable sourceAtoms (markedReturns V W' W'ᶜ) := by
  obtain ⟨n, hn⟩ := hb
  let X := fun a z => V (a,z)
  let K := {w : (A × Ends) × Plane | w.2 ∈ trial (X w.1.1) (sliceAt W' w.1.1) n w.1.2}
  let p := DefMap.var (T := sourceAtoms) (X := (A × Ends) × Plane)
  have hk : Definable sourceAtoms K := by
    have hc := chains_definable (squarePassage source_tests source_supply) hp hv hw.compl n
    exact (plane_eq p.fst.snd.fst p.fst.snd.snd).compl.inter
      ((((plane_eq p.snd p.fst.snd.fst).union (plane_eq p.snd p.fst.snd.snd)).inter
        (p.fst.test hc)).union (joints_definable hw.compl hc))
  let E := {w : (A × Ends) × Plane | w.2 ∈
    connectedComponentIn (sliceAt W' w.1.1 ∪ sliceAt K w.1) w.1.2.1}
  let H := {w : (A × Ends) × Plane | (w.1.1,w.2) ∉ W' ∧ w ∉ K}
  let V' := fun w : (A × Ends) × Plane => V (w.1.1,w.2)
  have hv' : DefMap sourceAtoms univ V' := (p.fst.fst.pair p.snd).map hv
  have hp' : PolynomialFamily d V' := fun a => hp a.1
  have hw' := (p.fst.fst.pair p.snd).test hw
  have he : Definable sourceAtoms E :=
    (p.fst.pair (p.fst.snd.fst.pair p.snd)).test (family_components source_tests (hw'.union hk))
  have hh : Definable sourceAtoms H := hw'.compl.inter hk.compl
  have heC (r : A × Ends) : IsPreconnected (sliceAt E r) := by
    change IsPreconnected (connectedComponentIn (sliceAt W' r.1 ∪ sliceAt K r) r.2.1)
    exact isPreconnected_connectedComponentIn
  have heD (r : A × Ends) : Disjoint (sliceAt H r) (sliceAt E r) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨h₁, h₂⟩ h₃
    exact (connectedComponentIn_subset _ _ h₃).elim h₁ h₂
  have hr := (common_expansion.firstReturns hp' hv' he hh heC heD).2
  let q := DefMap.var (T := sourceAtoms) (X := ((A × Ends) × Plane) × Ends)
  have hs := (((q.fst.fst.fst.pair q.snd).pair q.fst.fst.snd).pair q.fst.snd).test hr
  have eqn : markedReturns V W' W'ᶜ =
      {w | (w.1.1,w.1.2.1) ∈ W' ∧ (w.1.1,w.1.2.2) ∈ W' ∧
        (w ∈ K ∨ ∃ r : Ends, (((w.1.1,r),w.1.2),w.2) ∈ markedReturns V' E H)} := by
    refine Set.ext fun ⟨⟨a,x,y⟩,z⟩ => and_congr_right fun hx => and_congr_right fun hy => ?_
    exact search (fun b => hp.analytic a b (mem_univ _)) (hn a) hx hy
  rw [eqn]
  exact ((p.fst.fst.pair p.fst.snd.fst).test hw).inter
    (((p.fst.fst.pair p.fst.snd.snd).test hw).inter (hk.union hs.ex))

end

/-- The component criterion for joint definability, in the same
o-minimal expansion as the original connected-target theorem. -/
def DisconnectedCriterion : Prop :=
  ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {d : ℕ} {V : A × Plane → Plane} {W : Set (A × Plane)},
    PolynomialFamily d V → DefMap sourceAtoms univ V → Definable sourceAtoms W →
    (Definable sourceAtoms (markedReturns V W Wᶜ) ↔ AllInteriors V W) ∧
    (Definable sourceAtoms (markedReturns V W Wᶜ) ↔ UniformReferences V W)

/-- Proposition 7.4, using one bound on chain depth in place of
one bound on the number of legs. -/
theorem disconnected_criterion : DisconnectedCriterion := by
  intro A _ _ _ d V W hp hv hw
  refine ⟨marked_iff_interiors hp hw, ?_, marked_of_references hp hv hw⟩
  intro hm
  obtain ⟨n, hn⟩ := depth_of_all_marks hp hv hm
  refine ⟨n, ?_⟩
  rintro a x hx y hy hsep ⟨t, γ, h, rfl, rfl⟩
  have hne : γ 0 ≠ γ t := by
    intro he
    apply hsep
    rw [← he]
    exact mem_connectedComponentIn hx
  exact ⟨t, γ, h, hn a γ t h hx hy, hne,
    .inl ⟨mem_connectedComponentIn hx, mem_connectedComponentIn hy⟩⟩

#print axioms disconnected_criterion

end DulacOmin.Returns
