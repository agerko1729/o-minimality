import KneserStage

/-!
# Finite depth suffices for the strict height inequality

The extra slow scale is the original Abel value of a block containing a
slowest logarithmic scale. There is no hypothesis on the relative order
of the Abel values. Adjoining rational reciprocals gives the strict
inequality in the original polynomial ring.
-/

set_option autoImplicit false

noncomputable section
namespace KneserFinite

open Filter KneserJets KneserRates AbelFormalization
open scoped Topology

/-- The hypotheses are exactly the Abel conditions, sequence limits,
jet accuracies at depth zero and gaps at the boundary of the stated ranges.
Stage.w has been translated so its limit is zero. -/
def FiniteDepth : Prop :=
  ∀ (A : ℝ → ℝ), IsAbel A → ∀ (p m : ℕ) [NeZero m] (S : Stage p m),
    S.Accuracy A → S.Boundary → (S.H A).height < (↑(p+m) : ℕ∞)

namespace Stage

variable {p m : ℕ} [NeZero m] (S : Stage p m) {A : ℝ → ℝ}

theorem slowest (hg : S.Boundary) :
    ∃ i : S.Fast, ∀ j, ∀ᶠ n in atTop, S.U i n ≤ S.U j n := by
  classical
  have hd : ∀ᶠ n in atTop, ∀ i j, Gap (S.U i) (S.U j) → S.U i n < S.U j n := by
    simp only [eventually_all]
    exact fun i j hij => gap_lt hij (S.U_top j)
  obtain ⟨n,hn⟩ := hd.exists
  have : Nonempty S.Fast := ⟨⟨0,⟨0,S.width_pos 0⟩⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => S.U i n) Finset.univ_nonempty
  refine ⟨i,fun j => ?_⟩
  by_cases he : i = j
  · subst j
    exact Eventually.of_forall fun _ => le_rfl
  rcases S.gap hg _ _ he with hl | hl
  · exact (gap_lt hl (S.U_top j)).mono fun _ h => h.le
  · exact ((not_lt_of_ge (hi j (Finset.mem_univ _))) (hn _ _ hl)).elim

/-- One rate per fast variable and one extra Abel rate. -/
theorem ordered_rates (hA : IsAbel A) (he : S.Accuracy A) (hg : S.Boundary) :
    ∃ Z : Fin (Nat.card S.Fast + 1) → Seq,
      (∀ i, Tendsto (Z i) atTop atTop) ∧ (∀ i, Poly S.M (Z i)) ∧
      (∀ i j, i < j → Gap (Z j) (Z i)) ∧ (∀ i, RationalAt S.M (S.evaluate A) (Z i)⁻¹) := by
  classical
  choose z hz hb using S.block_rate hA he
  obtain ⟨a,ha⟩ := S.slowest hg
  let t := A ∘ S.s a.1
  have ht : Tendsto t atTop atTop := hA.tendsto_atTop.comp (S.hs a.1)
  have hga : Gap t (S.U a) := by
    unfold U x
    rw [← depth_add]
    exact gap_abel hA (S.hs _) _
  have hslow (i) : Gap t (z i) :=
    (band_self ht).gap (hb i) (gap_mono hga (ha i) ht (S.U_top a))
  let r : S.Fast ⊕ Fin 1 → Seq := Sum.elim z (fun _ => t)
  have htop (i) : Tendsto (r i) atTop atTop := by
    rcases i with i | _
    · exact (hb i).grows
    · exact ht
  have hpoly (i) : Poly S.M (r i) := by
    rcases i with i | _
    · exact band_poly (hb i) (S.U_le i)
    · exact S.raw_poly hA he (.inr a.1)
  have hrat (i) : RationalAt S.M (S.evaluate A) (r i)⁻¹ := by
    apply RationalAt.inv _ (band_self (htop i)).divisor
    rcases i with i | _
    · exact hz i
    · exact S.eval_raw (.inr a.1)
  have hgap (i j) (hn : i ≠ j) : Gap (r i) (r j) ∨ Gap (r j) (r i) := by
    rcases i with i | i <;> rcases j with j | j
    · rcases S.gap hg i j (fun h => hn (by rw [h])) with h | h
      · exact Or.inl ((hb i).gap (hb j) h)
      · exact Or.inr ((hb j).gap (hb i) h)
    · exact Or.inr (hslow i)
    · exact Or.inl (hslow j)
    · exact (hn (by rw [Subsingleton.elim i j])).elim
  obtain ⟨e,horder⟩ := sort_scales (h := Nat.card S.Fast + 1)
    (by rw [Nat.card_sum,Nat.card_fin]) r htop hgap
  exact ⟨fun i => r (e i),fun i => htop _,fun i => hpoly _,horder,fun i => hrat _⟩

end Stage

theorem verified : FiniteDepth := by
  intro A hA p m hm S he hg
  obtain ⟨Z,hz,hp,horder,hr⟩ := S.ordered_rates hA he hg
  have h := rational_height (realAnalyticGerm_dimension p).le S.coeffs
    (along_converges S.w S.hw) (S.raw A) S.M_top (S.raw_poly hA he) Z hz (hp 0) horder hr
  have hH := S.H_eq hA he
  unfold Stage.evaluate at hH
  rw [← hH] at h
  have hc : Nat.card S.Vars = Nat.card S.Fast + m := by rw [Stage.Vars,Nat.card_sum,Nat.card_fin]
  rw [hc,show p+(Nat.card S.Fast + m) = (p+m) + Nat.card S.Fast by omega,
    Nat.add_comm (Nat.card S.Fast) 1,Nat.cast_add 1,Nat.cast_add (p+m),Nat.cast_one,← add_assoc] at h
  have hh := (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp h
  apply (ENat.add_one_le_iff _).mp hh
  intro ht
  rw [ht,top_add,top_le_iff] at hh
  exact ENat.natCast_ne_top _ hh

/-- info: 'KneserFinite.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verified

end KneserFinite
