import ImplicitGraphs

/-!
# Counting the regular arcs of an irreducible plane curve

Mark one point on each arc in a finite selection. Choose levels at
which all marks lie strictly inside the circle and away from the
critical locus. The marks themselves certify that the product of
the level polynomials is not divisible by the test factor.
Bézout counts points on both sides of each mark at once.

After restricting the abscissae to an open set, index each piece
by the original arc and the number of cuts passed in its
projection. A vertical line adds at most one piece per arc it meets.
-/

noncomputable section
open Set MvPolynomial PlaneBezout LegendreComparison
namespace LegendreGraphs

/-! ## The two vertical derivative levels and the circle -/

private def boundaryCurve (Q : Poly) (ε R : ℝ) : Poly :=
  ((pderiv 1 Q)^2 - C (ε^2)) * (X 0 ^ 2 + X 1 ^ 2 - C R)

private theorem boundary_deg (Q : Poly) (h : pderiv 1 Q ≠ 0) (ε R : ℝ) :
    (boundaryCurve Q ε R).totalDegree ≤ 2*Q.totalDegree := by
  have hd := degree_vertical h
  have hc (f : Poly) (c : ℝ) : (f - C c).totalDegree ≤ f.totalDegree := by
    simpa using totalDegree_sub f (C c)
  have hs (f : Poly) : (f^2).totalDegree ≤ 2*f.totalDegree := by
    simpa [pow_two, two_mul] using totalDegree_mul f f
  have hx (i : Fin 2) : ((X i : Poly)^2).totalDegree ≤ 2 := by
    simp
  have hv := (hc _ (ε^2)).trans (hs (pderiv 1 Q))
  have hr := (hc _ R).trans
    ((totalDegree_add _ _).trans (max_le (hx 0) (hx 1)))
  exact (totalDegree_mul _ _).trans ((add_le_add hv hr).trans (by omega))

private theorem boundary_eval (Q : Poly) (ε R x : ℝ) (y : ℝ → ℝ) :
    eval (xy y x) (boundaryCurve Q ε R) =
      (|value y (pderiv 1 Q) x|^2 - ε^2) * (x^2 + (y x)^2 - R) := by
  simp [boundaryCurve, xy, value, sq_abs]

private theorem not_dvd_at {Q P : Poly} {w : Point} (h : eval w Q = 0)
    (h' : eval w P ≠ 0) : ¬ Q ∣ P := by
  rintro ⟨f, rfl⟩
  exact h' (by simp [h])

private theorem boundary_bound {Q : Poly} (hQ : Irreducible Q) (hq : pderiv 1 Q ≠ 0)
    {ε R x : ℝ} {y : ℝ → ℝ} (hx : value y Q x = 0) (he : 0 < ε)
    (he' : ε < |value y (pderiv 1 Q) x|) (hr : x^2 + (y x)^2 < R) :
    (common Q (boundaryCurve Q ε R)).Finite ∧
      (common Q (boundaryCurve Q ε R)).ncard ≤ 2*Q.totalDegree^2 := by
  have hn : ¬ Q ∣ boundaryCurve Q ε R := by
    apply not_dvd_at hx
    rw [boundary_eval]
    exact mul_ne_zero (ne_of_gt (by nlinarith)) (ne_of_lt (sub_neg.mpr hr))
  obtain ⟨hf, hb⟩ := factor_bound _ _ hQ hn
  refine ⟨hf, hb.trans ?_⟩
  exact (Nat.mul_le_mul_left _ (boundary_deg Q hq ε R)).trans_eq (by ring)

private theorem levels {α : Type} (s : Finset α) (u v : α → ℝ) (hu : ∀ a ∈ s, 0 < u a) :
    ∃ ε R : ℝ, 0 < ε ∧ ∀ a ∈ s, ε < u a ∧ v a < R := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, one_pos, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨ε, R, he, hv⟩ := ih fun b hb => hu b (Finset.mem_insert_of_mem hb)
    have h := hu a (Finset.mem_insert_self _ _)
    refine ⟨min (u a / 2) ε, max (v a + 1) R, lt_min (half_pos h) he, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨(min_le_left _ _).trans_lt (half_lt_self h),
        (lt_add_one _).trans_le (le_max_left _ _)⟩
    exact ⟨(min_le_right _ _).trans_lt (hv b hb).1, (hv b hb).2.trans_le (le_max_right _ _)⟩

variable {Q : Poly}

/-! ## Count every finite selection before asserting finiteness -/

private theorem selected_bound (hQ : Irreducible Q) (hq : pderiv 1 Q ≠ 0)
    (s : Finset (MaxArc Q)) : s.card ≤ Q.totalDegree^2 := by
  classical
  by_cases hs : s.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  choose x hx using (fun a : MaxArc Q => a.val.nonempty)
  obtain ⟨ε, R, he, h⟩ :=
    levels s (fun a => |value a.val.y (pderiv 1 Q) (x a)|)
      (fun a => (x a)^2 + (a.val.y (x a))^2)
      (fun a _ => abs_pos.mpr (a.val.vertical _ (hx a)))
  obtain ⟨a, ha⟩ := hs
  obtain ⟨hf, hb⟩ :=
    boundary_bound hQ hq (a.val.lies _ (hx a)) he (h a ha).1 (h a ha).2
  have pair (b : s) := both b.val (hx b.val) he (h b.val b.property).1 (h b.val b.property).2
  choose l hl r hr hlr hb₁ hb₂ using pair
  let z (p : s × Bool) := if p.2 then l p.1 else r p.1
  have hz (p : s × Bool) : z p ∈ p.1.val.val.I := by
    dsimp [z]; split_ifs <;> first | exact hl p.1 | exact hr p.1
  have hit (p : s × Bool) : xy p.1.val.val.y (z p) ∈ hf.toFinset := by
    rw [hf.mem_toFinset]
    refine ⟨p.1.val.val.lies _ (hz p), ?_⟩
    rw [boundary_eval]
    have hh : |value p.1.val.val.y (pderiv 1 Q) (z p)| = ε ∨
        (z p)^2 + (p.1.val.val.y (z p))^2 = R := by
      dsimp only [z]; split_ifs <;> first | exact hb₁ p.1 | exact hb₂ p.1
    rcases hh with hh | hh <;> simp [hh]
  let f : s × Bool → hf.toFinset := fun p => ⟨_, hit p⟩
  have inj : Function.Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ hbc
    have h₀ : z (b,i) = z (c,j) := congrArg (fun v => v.val 0) hbc
    have h₁ : b.val.val.y (z (b,i)) = c.val.val.y (z (c,j)) :=
      congrArg (fun v => v.val 1) hbc
    have heq : b = c := Subtype.ext (unique (hz (b,i)) (h₀.symm ▸ hz (c,j))
      (by rwa [← h₀] at h₁))
    subst c
    cases i <;> cases j <;> simp [z, (hlr b).ne, (hlr b).ne'] at h₀ ⊢
  have hc := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Fintype.card_coe] at hc
  rw [Set.ncard_eq_toFinset_card _ hf] at hb
  omega

/-- Both finiteness and the degree-squared estimate for maximal regular graphs. -/
def MaximalBound : Prop :=
  ∀ (Q : Poly), Irreducible Q → pderiv 1 Q ≠ 0 →
    Finite (MaxArc Q) ∧ Nat.card (MaxArc Q) ≤ Q.totalDegree^2

theorem maximal_bound : MaximalBound := by
  intro Q hQ hq
  classical
  have hf : (univ : Set (MaxArc Q)).Finite := by
    by_contra! hInf
    obtain ⟨s, _, hs⟩ := Set.Infinite.exists_subset_card_eq hInf (Q.totalDegree^2 + 1)
    have := selected_bound hQ hq s
    omega
  have : Finite (MaxArc Q) := Set.finite_univ_iff.mp hf
  let _ := Fintype.ofFinite (MaxArc Q)
  exact ⟨inferInstance, by simpa using selected_bound hQ hq Finset.univ⟩

/-- info: 'LegendreGraphs.maximal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms maximal_bound

/-! ## The cuts crossed by maximal arcs -/

private theorem vertical_bound {Q : Poly} (hQ : Irreducible Q)
    (t : ℝ) (a : MaxArc Q) (ha : t ∈ a.val.I) :
    (common Q (X 0 - C t)).Finite ∧ (common Q (X 0 - C t)).ncard ≤ Q.totalDegree := by
  have hn : ¬ Q ∣ (X 0 - C t) := by
    obtain ⟨l, r, htr, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (a.val.domain.mem_nhds ha)
    obtain ⟨x, hx, hx'⟩ := exists_between htr.2
    apply not_dvd_at (a.val.lies x (hs ⟨htr.1.trans hx, hx'⟩))
    simpa [xy] using sub_ne_zero.mpr hx.ne'
  obtain ⟨hf, hc⟩ := factor_bound _ _ hQ hn
  have hd : (X 0 - C t : Poly).totalDegree ≤ 1 := by
    simpa using totalDegree_sub (X 0 : Poly) (C t)
  exact ⟨hf, hc.trans (by simpa using Nat.mul_le_mul_left Q.totalDegree hd)⟩

private abbrev Crossing (Q : Poly) (t : ℝ) := {a : MaxArc Q // t ∈ a.val.I}

private theorem crossing_bound (hQ : Irreducible Q) (t : ℝ) [Finite (MaxArc Q)] :
    Nat.card (Crossing Q t) ≤ Q.totalDegree := by
  classical
  let _ := Fintype.ofFinite (Crossing Q t)
  rw [Nat.card_eq_fintype_card]
  cases isEmpty_or_nonempty (Crossing Q t)
  · simp
  obtain ⟨⟨a, ha⟩⟩ := ‹Nonempty (Crossing Q t)›
  obtain ⟨hf, hb⟩ := vertical_bound hQ t a ha
  let f : Crossing Q t → hf.toFinset := fun b =>
    ⟨xy b.val.val.y t, hf.mem_toFinset.mpr ⟨b.val.val.lies t b.property, by simp [xy]⟩⟩
  have inj : Function.Injective f := by
    intro b c he
    exact Subtype.ext (unique b.property c.property (congrArg (fun v => v.val 1) he))
  have hc := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe] at hc
  rw [Set.ncard_eq_toFinset_card _ hf] at hb
  exact hc.trans hb

/-! ## Split a graph according to how many cuts it has passed -/

open Filter Topology
open scoped Classical

private def cutsOn (C : Finset ℝ) (a : MaxArc Q) := C.filter (· ∈ a.val.I)
private def before (C : Finset ℝ) (x : ℝ) := C.filter (· < x)

private theorem before_mono (C : Finset ℝ) : Monotone (before C) := by
  intro x y h t ht
  obtain ⟨ht, htx⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨ht, htx.trans_le h⟩

private theorem before_eventually {C : Finset ℝ} {x : ℝ} (hx : x ∉ C) :
    ∀ᶠ y in 𝓝 x, before C y = before C x := by
  have h : ∀ᶠ y in 𝓝 x, ∀ t ∈ C, t < y ↔ t < x := by
    rw [eventually_all_finset]
    intro t ht
    rcases lt_or_gt_of_ne (show t ≠ x from fun he => hx (he ▸ ht)) with h | h
    · filter_upwards [eventually_gt_nhds h] with y hy
      exact iff_of_true hy h
    · filter_upwards [eventually_lt_nhds h] with y hy
      exact iff_of_false hy.not_gt h.not_gt
  exact h.mono fun y hy => Finset.filter_congr hy

private abbrev Index (Q : Poly) (C : Finset ℝ) :=
  Σ a : MaxArc Q, Fin ((cutsOn C a).card + 1)

private def part {C : Finset ℝ} (U : Set ℝ) (i : Index Q C) : Set ℝ :=
  {x | x ∈ i.1.val.I ∧ x ∈ U ∧ (before (cutsOn C i.1) x).card = i.2.val}

private theorem part_open {U : Set ℝ} (hU : IsOpen U)
    {C : Finset ℝ} (hout : ∀ t ∈ C, t ∉ U) (i : Index Q C) : IsOpen (part U i) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨ha, hu, hc⟩
  have hx : x ∉ cutsOn C i.1 := fun ht => hout x (Finset.mem_filter.mp ht).1 hu
  filter_upwards [i.1.val.domain.mem_nhds ha, hU.mem_nhds hu, before_eventually hx]
    with z h₁ h₂ h₃
  exact ⟨h₁, h₂, by rw [h₃, hc]⟩

private theorem part_interval {U : Set ℝ} {C : Finset ℝ}
    (hsep : ∀ a ∈ U, ∀ b ∈ U, a < b → ¬ Icc a b ⊆ U → ∃ t ∈ C, a < t ∧ t < b)
    (i : Index Q C) : (part U i).OrdConnected := by
  constructor
  rintro x ⟨hx, hxU, hcx⟩ y ⟨hy, hyU, hcy⟩ z hz
  have hxy := hz.1.trans hz.2
  have ha := i.1.val.interval.out hx hy
  have hm := before_mono (cutsOn C i.1)
  have he := Finset.eq_of_subset_of_card_le (hm hxy) (hcy.trans hcx.symm).le
  have hu : Icc x y ⊆ U := by
    by_contra hn
    have hlt : x < y := by
      rcases eq_or_lt_of_le hxy with rfl | h
      · exact (hn (by simpa using hxU)).elim
      exact h
    obtain ⟨t, ht, h₁, h₂⟩ := hsep x hxU y hyU hlt hn
    have ht' : t ∈ before (cutsOn C i.1) y := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨ht, ha ⟨h₁.le, h₂.le⟩⟩, h₂⟩
    rw [← he] at ht'
    exact h₁.not_gt (Finset.mem_filter.mp ht').2
  exact ⟨ha hz, hu hz, le_antisymm
    ((Finset.card_le_card (hm hz.2)).trans_eq hcy)
    (hcx.symm.trans_le (Finset.card_le_card (hm hz.1)))⟩

private theorem index_bound (hQ : Irreducible Q) (hq : pderiv 1 Q ≠ 0)
    (C : Finset ℝ) [Fintype (MaxArc Q)] :
    Fintype.card (Index Q C) ≤ Q.totalDegree^2 + Q.totalDegree * C.card := by
  have h := (maximal_bound Q hQ hq).2
  rw [Nat.card_eq_fintype_card] at h
  have hC : (∑ a : MaxArc Q, (cutsOn C a).card) ≤ Q.totalDegree * C.card := by
    simp only [cutsOn, Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ t ∈ C, Q.totalDegree := by
        apply Finset.sum_le_sum
        intro t _
        have ht := crossing_bound hQ t
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter] at ht
        exact ht
      _ = _ := by simp [mul_comm]
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Nat.cast_id]
  omega

private theorem part_disjoint {U : Set ℝ} {C : Finset ℝ} {i j : Index Q C} {x x' : ℝ}
    (hx : x ∈ part U i) (hx' : x' ∈ part U j)
    (he : xy i.1.val.y x = xy j.1.val.y x') : i = j := by
  have hx₀ : x = x' := congrFun he 0
  subst x'
  rcases i with ⟨a, l⟩
  rcases j with ⟨b, r⟩
  have hab : a = b := unique hx.1 hx'.1 (congrFun he 1)
  subst b
  have heq : l = r := Fin.ext (hx.2.2.symm.trans hx'.2.2)
  subst r
  rfl

private theorem part_cover {U : Set ℝ} (C : Finset ℝ) {x y : ℝ} (hx : x ∈ U)
    (hq : eval ![x,y] Q = 0) (hv : eval ![x,y] (pderiv 1 Q) ≠ 0) :
    ∃ i : Index Q C, x ∈ part U i ∧ i.1.val.y x = y := by
  obtain ⟨a, ha, hy⟩ := cover hq hv
  let j : Fin ((cutsOn C a).card + 1) :=
    ⟨(before (cutsOn C a) x).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
  exact ⟨⟨a,j⟩, ⟨ha, hx, rfl⟩, hy⟩

end LegendreGraphs

namespace LegendreComparison
open LegendreGraphs

/-- A family of disjoint graphs covering the entire regular locus above U.
Cuts outside U must separate any two points in different intervals of U. -/
def Decomposition : Prop :=
  ∀ (Q : Poly), Irreducible Q → pderiv 1 Q ≠ 0 →
    ∀ (U : Set ℝ), IsOpen U → ∀ cuts : Finset ℝ,
      (∀ t ∈ cuts, t ∉ U) →
      (∀ a ∈ U, ∀ b ∈ U, a < b → ¬ Icc a b ⊆ U → ∃ t ∈ cuts, a < t ∧ t < b) →
    ∃ (k : ℕ) (I : Fin k → Set ℝ) (y : Fin k → ℝ → ℝ),
      k ≤ Q.totalDegree^2 + Q.totalDegree * cuts.card ∧
      (∀ i, IsOpen (I i)) ∧ (∀ i, (I i).OrdConnected) ∧ (∀ i, I i ⊆ U) ∧
      (∀ i x, x ∈ I i → DifferentiableAt ℝ (y i) x ∧ value (y i) Q x = 0 ∧
        value (y i) (pderiv 1 Q) x ≠ 0) ∧
      (∀ i j x x', x ∈ I i → x' ∈ I j → xy (y i) x = xy (y j) x' → i = j) ∧
      (∀ x ∈ U, ∀ z, eval ![x,z] Q = 0 → eval ![x,z] (pderiv 1 Q) ≠ 0 →
        ∃ i, x ∈ I i ∧ y i x = z)

theorem decompose : Decomposition := by
  classical
  intro Q hQ hq U hU C hout hsep
  have := (maximal_bound Q hQ hq).1
  let _ := Fintype.ofFinite (MaxArc Q)
  let A := {i : Index Q C // (part U i).Nonempty}
  let k := Fintype.card A
  let e : Fin k ≃ A := (Fintype.equivFin A).symm
  let I (i : Fin k) := part U (e i).val
  let y (i : Fin k) := (e i).val.1.val.y
  have hk : k ≤ Fintype.card (Index Q C) :=
    Fintype.card_le_of_injective (fun a : A => a.val) Subtype.val_injective
  refine ⟨k, I, y, hk.trans (index_bound hQ hq C),
    fun i => part_open hU hout (e i).val, fun i => part_interval hsep (e i).val,
    fun _ _ hx => hx.2.1, ?_, ?_, ?_⟩
  · intro i x hx
    exact ⟨(e i).val.1.val.dy x hx.1, (e i).val.1.val.lies x hx.1,
      (e i).val.1.val.vertical x hx.1⟩
  · intro i j x x' hx hx' he
    exact e.injective (Subtype.ext (part_disjoint hx hx' he))
  · intro x hx z hz hr
    obtain ⟨i, hi, hy⟩ := part_cover C hx hz hr
    obtain ⟨j, hj⟩ := e.surjective (⟨i, x, hi⟩ : A)
    exact ⟨j, by simpa only [I, hj] using hi, by simpa only [y, hj] using hy⟩

/-- info: 'LegendreComparison.decompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decompose

end LegendreComparison
