module

public import DisconnectedReturn.Fixed

@[expose] public section

/-!
# Recovering marked returns by varying the allowed interior

For a returning pair, the unrestricted marks give the whole closed
trace. Testing its part off the target imposes any desired interior
condition. Conversely one extra plane parameter lets the interior
exclude a single point. The endpoints must then be tested separately.
-/

set_option autoImplicit false
noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge

namespace DulacOmin.Returns

section

variable {X : Plane → Plane} {W J : Set Plane} {x y z : Plane}

private theorem interior_test (ha : ∀ p, AnalyticAt ℝ X p) (hj : Disjoint J W)
    (hx : x ∈ W) (hy : y ∈ W) :
    Travel X J x y ↔ Travel X Wᶜ x y ∧
      ∀ u, Marked X Wᶜ x y u → u ∉ W → u ∈ J := by
  constructor
  · rintro ⟨t, γ, h, rfl, rfl⟩
    have k : Segment X Wᶜ γ 0 t :=
      ⟨h.lt, h.deriv, h.regular, fun s hs => Set.disjoint_left.mp hj (h.inside s hs)⟩
    refine ⟨⟨t, γ, k, rfl, rfl⟩, ?_⟩
    intro u hu hn
    obtain ⟨s, hs, rfl⟩ := (k.marked_trace ha hy u).mp hu
    rcases hs.1.eq_or_lt with rfl | h₀
    · exact (hn hx).elim
    rcases hs.2.eq_or_lt with rfl | h₁
    · exact (hn hy).elim
    exact h.inside s ⟨h₀, h₁⟩
  rintro ⟨⟨t, γ, h, rfl, rfl⟩, test⟩
  refine ⟨t, γ, ⟨h.lt, h.deriv, h.regular, ?_⟩, rfl, rfl⟩
  intro s hs
  exact test _ ⟨t, γ, h, rfl, rfl, s, Ioo_subset_Icc_self hs, rfl⟩ (h.inside s hs)

private theorem puncture_test (ha : ∀ p, AnalyticAt ℝ X p) (hy : y ∈ W) :
    Marked X Wᶜ x y z ↔ Travel X Wᶜ x y ∧
      (z = x ∨ z = y ∨ ¬Travel X {u | u ∉ W ∧ u ≠ z} x y) := by
  constructor
  · intro h
    refine ⟨h.travel, ?_⟩
    by_cases hj : Travel X {u | u ∉ W ∧ u ≠ z} x y
    swap
    · exact .inr (.inr hj)
    obtain ⟨t, γ, k, rfl, rfl⟩ := hj
    have κ : Segment X Wᶜ γ 0 t :=
      ⟨k.lt, k.deriv, k.regular, fun s hs => (k.inside s hs).1⟩
    obtain ⟨s, hs, he⟩ := (κ.marked_trace ha hy z).mp h
    rcases hs.1.eq_or_lt with rfl | h₀
    · exact .inl he.symm
    rcases hs.2.eq_or_lt with rfl | h₁
    · exact .inr (.inl he.symm)
    exact ((k.inside s ⟨h₀, h₁⟩).2 he).elim
  rintro ⟨h, rfl | rfl | hn⟩
  · exact h.first
  · exact h.last
  by_contra no
  obtain ⟨t, γ, k, rfl, rfl⟩ := h
  apply hn
  refine ⟨t, γ, ⟨k.lt, k.deriv, k.regular, ?_⟩, rfl, rfl⟩
  intro s hs
  exact ⟨k.inside s hs, fun he => no ⟨t, γ, k, rfl, rfl, s, Ioo_subset_Icc_self hs, he⟩⟩

end

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {d : ℕ} {V : A × Plane → Plane} {W : Set (A × Plane)}

/-- The field and target use the original parameter in A. The permitted
interior also has arbitrary independent parameters in B. -/
def AllInteriors (V : A × Plane → Plane) (W : Set (A × Plane)) : Prop :=
  ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (H : Set ((A × B) × Plane)), Definable sourceAtoms H →
    (∀ e : A × B, Disjoint (sliceAt H e) (sliceAt W e.1)) →
    Definable sourceAtoms (returns (fun w => V (w.1.1, w.2)) {w | (w.1.1, w.2) ∈ W} H)

/-- Proposition 7.4, the equivalence of (1) and (2) in the common expansion. -/
theorem marked_iff_interiors (hp : PolynomialFamily d V) (hw : Definable sourceAtoms W) :
    Definable sourceAtoms (markedReturns V W Wᶜ) ↔ AllInteriors V W := by
  have ha (a : A) (p : Plane) : AnalyticAt ℝ (fun z => V (a,z)) p :=
    hp.analytic a p (mem_univ _)
  constructor
  · intro hm B _ _ _ H hh hd
    let V' := fun w : (A × B) × Plane => V (w.1.1, w.2)
    let E := {w : (A × B) × Plane | (w.1.1, w.2) ∈ W}
    change Definable sourceAtoms (returns V' E H)
    have he : returns V' E H = {w | (w.1.1, w.2) ∈ returns V W Wᶜ ∧
        ∀ z, ((w.1.1, w.2), z) ∈ markedReturns V W Wᶜ →
          (w.1.1, z) ∉ W → (w.1, z) ∈ H} := by
      refine Set.ext fun ⟨e, x, y⟩ => ?_
      constructor
      · rintro ⟨hx, hy, h⟩
        obtain ⟨h', test⟩ := (interior_test (ha e.1) (hd e) hx hy).mp h
        exact ⟨⟨hx, hy, h'⟩, fun z hz => test z hz.2.2⟩
      rintro ⟨⟨hx, hy, h⟩, test⟩
      exact ⟨hx, hy, (interior_test (ha e.1) (hd e) hx hy).mpr
        ⟨h, fun z hz => test z ⟨hx, hy, hz⟩⟩⟩
    rw [he]
    let p := DefMap.var (T := sourceAtoms) (X := (A × B) × Ends)
    let q := DefMap.var (T := sourceAtoms) (X := ((A × B) × Ends) × Plane)
    have hr := (p.fst.fst.pair p.snd).test (returns_definable_of_marks hm)
    have hk := ((q.fst.fst.fst.pair q.fst.snd).pair q.snd).test hm
    have hn := ((q.fst.fst.fst.pair q.snd).test hw).compl
    exact hr.inter (hk.imp (hn.imp ((q.fst.fst.pair q.snd).test hh))).every
  intro hall
  let V' := fun w : (A × Plane) × Plane => V (w.1.1, w.2)
  let E := {w : (A × Plane) × Plane | (w.1.1, w.2) ∈ W}
  let H := {w : (A × Plane) × Plane | w ∉ E ∧ w.2 ≠ w.1.2}
  let p := DefMap.var (T := sourceAtoms) (X := (A × Plane) × Plane)
  have he : Definable sourceAtoms E := (p.fst.fst.pair p.snd).test hw
  have hh : Definable sourceAtoms H := he.compl.inter (plane_eq p.snd p.fst.snd).compl
  have hr : Definable sourceAtoms (returns V' E Eᶜ) :=
    hall Eᶜ he.compl (fun _ => Set.disjoint_left.mpr (fun _ hz => hz))
  have hj : Definable sourceAtoms (returns V' E H) :=
    hall H hh (fun _ => Set.disjoint_left.mpr (fun _ hz => hz.1))
  have eq : markedReturns V W Wᶜ =
      {w | ((w.1.1, w.2), w.1.2) ∈ returns V' E Eᶜ ∧
        (w.2 = w.1.2.1 ∨ w.2 = w.1.2.2 ∨ ((w.1.1, w.2), w.1.2) ∉ returns V' E H)} := by
    refine Set.ext fun ⟨⟨a, x, y⟩, z⟩ => ?_
    constructor
    · rintro ⟨hx, hy, h⟩
      obtain ⟨h', test⟩ := (puncture_test (W := sliceAt W a) (ha a) hy).mp h
      refine ⟨⟨hx, hy, h'⟩, ?_⟩
      rcases test with h₀ | h₁ | hn
      · exact .inl h₀
      · exact .inr (.inl h₁)
      exact .inr (.inr (fun h'' => hn h''.2.2))
    rintro ⟨⟨hx, hy, h⟩, test⟩
    refine ⟨hx, hy, (puncture_test (W := sliceAt W a) (ha a) hy).mpr ⟨h, ?_⟩⟩
    rcases test with h₀ | h₁ | hn
    · exact .inl h₀
    · exact .inr (.inl h₁)
    exact .inr (.inr (fun h' => hn ⟨hx, hy, h'⟩))
  rw [eq]
  let q := DefMap.var (T := sourceAtoms) (X := (A × Ends) × Plane)
  let reorder := (q.fst.fst.pair q.snd).pair q.fst.snd
  exact (reorder.test hr).inter ((plane_eq q.snd q.fst.snd.fst).union
    ((plane_eq q.snd q.fst.snd.snd).union (reorder.test hj).compl))

#print axioms marked_iff_interiors

end DulacOmin.Returns
