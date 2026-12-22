import KneserApprox
import AbelFormalization.AnalyticGermNoetherian

/-!
# The stage ring in the finite-depth proposition

Translate the germ coordinates so their limit is zero, and number the
retained blocks by Fin m. The summands of Vars are the argument/jet
variables and the Abel values, respectively. Jet index j denotes the
Taylor coefficient of order j+1.
-/

set_option autoImplicit false

noncomputable section
namespace KneserFinite

open Filter KneserJets KneserRates AbelFormalization
open scoped Topology

variable {p m : ℕ}

def along (w : ℕ → Fin p → ℝ) (hw : Tendsto w atTop (𝓝 0)) :
    RealAnalyticGerm p →+* KneserRates.Tail where
  toFun a := a.val.compTendsto w hw
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    obtain ⟨f,hf,rfl⟩ := exists_analyticGerm_representative a
    obtain ⟨g,hg,rfl⟩ := exists_analyticGerm_representative b
    rfl
  map_mul' a b := by
    obtain ⟨f,hf,rfl⟩ := exists_analyticGerm_representative a
    obtain ⟨g,hg,rfl⟩ := exists_analyticGerm_representative b
    rfl

theorem along_converges (w : ℕ → Fin p → ℝ) (hw : Tendsto w atTop (𝓝 0)) :
    Converges (along w hw) := by
  intro a
  obtain ⟨f,hf,rfl⟩ := exists_analyticGerm_representative a
  exact ⟨f 0,(hf.continuousAt.tendsto.comp hw).congr' (rep_eq rfl)⟩

structure Stage (p m : ℕ) where
  w : ℕ → Fin p → ℝ
  hw : Tendsto w atTop (𝓝 0)
  s : Fin m → Seq
  hs : ∀ i, Tendsto (s i) atTop atTop
  k : Fin m → ℕ
  d : Fin m → ℕ
  hd : ∀ i, 0 < d i
  Y : Fin m → ℕ → Seq

namespace Stage

variable (S : Stage p m)

def width (i : Fin m) := if S.k i = 0 then S.d i + 1 else S.d i
def x (i : Fin m) : Seq := depth (S.s i) (S.k i)
abbrev Fast := Σ i, Fin (S.width i)
abbrev Vars := S.Fast ⊕ Fin m

def U (b : S.Fast) : Seq := depth (S.x b.1) b.2

def raw (A : ℝ → ℝ) : S.Vars → Seq
  | .inl ⟨i,j⟩ =>
    if S.k i = 0 then if j.val = 0 then S.x i else S.Y i (j.val-1)
    else alpha A (S.x i) j
  | .inr i => A ∘ S.s i

def coeffs := along S.w S.hw
def evaluate (A : ℝ → ℝ) := extend S.coeffs (S.raw A)

def Accuracy (A : ℝ → ℝ) :=
  ∀ i, S.k i = 0 → ∀ j < S.d i, InitialError (S.x i) (S.Y i j) (alpha A (S.x i) j) (S.d i)

/-- Test the last row and the last column of each pair of depth ranges. -/
def Boundary :=
  ∀ i l, i ≠ l → ∀ a < S.width i, ∀ b < S.width l,
    a+1 = S.width i ∨ b+1 = S.width l →
    Gap (depth (S.x i) a) (depth (S.x l) b) ∨ Gap (depth (S.x l) b) (depth (S.x i) a)

theorem width_pos (i) : 0 < S.width i := by
  unfold width
  split <;> simp [S.hd]

theorem x_top (i) : Tendsto (S.x i) atTop atTop := depth_top (S.hs i) (S.k i)

theorem U_top (b : S.Fast) : Tendsto (S.U b) atTop atTop := depth_top (S.x_top _) _

theorem gap (hh : S.Boundary) (b c : S.Fast) (hne : b ≠ c) :
    Gap (S.U b) (S.U c) ∨ Gap (S.U c) (S.U b) := by
  obtain ⟨i,a⟩ := b
  obtain ⟨l,b⟩ := c
  by_cases h : i = l
  · subst l
    have hn : a ≠ b := fun e => hne (by rw [e])
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · exact Or.inr (gap_depth (S.x_top i) hlt)
    · exact Or.inl (gap_depth (S.x_top i) hlt)
  have ha := a.isLt
  have hb := b.isLt
  refine boundary_suffices (S.width i-1) (S.width l-1) _ _
    (depth_tower (S.x_top i) _) (depth_tower (S.x_top l) _) ?_ a (by omega) b (by omega)
  intro j hj j' hj' hor
  exact hh i l h j (by omega) j' (by omega) (by omega)

variable [NeZero m]

def M : Seq := fun n => Finset.univ.sup' Finset.univ_nonempty (fun i => S.x i n)

def H (A : ℝ → ℝ) : Ideal (MvPolynomial S.Vars (RealAnalyticGerm p)) :=
  Ideal.span {P | Negligible S.M (rep (S.evaluate A P))}

theorem x_le (i) (n) : S.x i n ≤ S.M n :=
  Finset.le_sup' (fun b => S.x b n) (Finset.mem_univ i)

theorem M_top : Tendsto S.M atTop atTop :=
  tendsto_atTop_mono (S.x_le 0) (S.x_top 0)

theorem U_le (b : S.Fast) : ∀ᶠ n in atTop, S.U b n ≤ S.M n :=
  (depth_le (S.x_top b.1) b.2).mono fun n hn => hn.trans (S.x_le _ n)

variable {A : ℝ → ℝ}

theorem eval_scalars : Scalars S.M (S.evaluate A) := by
  intro c
  refine RationalAt.value (MvPolynomial.C (analyticGermOf (fun _ => c) analyticAt_const)) ?_
  rw [evaluate, extend_C]; rfl

theorem eval_raw (b : S.Vars) : RationalAt S.M (S.evaluate A) (S.raw A b) :=
  RationalAt.value (MvPolynomial.X b) (extend_X _ _ _)

theorem raw_poly (hA : IsAbel A) (he : S.Accuracy A) (b : S.Vars) :
    Poly S.M (S.raw A b) := by
  rcases b with ⟨i,j⟩ | i
  · have htop := S.x_top i
    have hle := Eventually.of_forall (f := atTop) (S.x_le i)
    apply poly_le ((htop.eventually_ge_atTop 0).and hle)
    by_cases h0 : S.k i = 0
    · rw [raw, ite_eq_left h0]
      by_cases hj : j.val = 0
      · rw [ite_eq_left hj]
        exact band_poly (band_self htop) (Eventually.of_forall fun _ => le_rfl)
      · rw [ite_eq_right hj]
        have hl := j.isLt
        simp only [width,h0,ite_true] at hl
        exact (he i h0 _ (by omega)).poly htop (alpha_bounded hA htop _)
    · rw [raw, ite_eq_right h0]
      exact alpha_bounded hA htop _
  · have ht := hA.tendsto_atTop.comp (S.hs i)
    apply band_poly (band_self ht)
    exact (gap_lt (gap_abel hA (S.hs i) _) (S.x_top i)).mono fun n h => h.le.trans (S.x_le i n)

theorem H_eq (hA : IsAbel A) (he : S.Accuracy A) :
    S.H A = ideal S.M (S.evaluate A) S.M_top
      (((along_converges S.w S.hw).grows S.M_top).extend S.M_top (S.raw_poly hA he)) :=
  Ideal.span_eq (ideal S.M (S.evaluate A) S.M_top
    (((along_converges S.w S.hw).grows S.M_top).extend S.M_top (S.raw_poly hA he)))

/-- One rational rate for each argument or jet variable. -/
theorem block_rate (hA : IsAbel A) (he : S.Accuracy A) (b : S.Fast) :
    ∃ z, RationalAt S.M (S.evaluate A) z ∧ Band (S.U b) z := by
  obtain ⟨i,⟨j,hj⟩⟩ := b
  change ∃ z, RationalAt S.M (S.evaluate A) z ∧ Band (depth (S.x i) j) z
  have hx := S.x_top i
  have hc := S.eval_scalars (A := A)
  have hy (l : ℕ) (hl : l < S.width i) :=
    S.eval_raw (A := A) (Sum.inl ⟨i,⟨l,hl⟩⟩)
  by_cases h0 : S.k i = 0
  · have hw : S.width i = S.d i+1 := ite_eq_left h0
    have hX : RationalAt S.M (S.evaluate A) (S.x i) := by
      simpa [raw,h0] using hy 0 (by omega)
    cases j with
    | zero => exact ⟨_,hX,band_self hx⟩
    | succ j =>
      have hY (l : ℕ) (hl : l < S.d i) : RationalAt S.M (S.evaluate A) (S.Y i l) := by
        simpa [raw,h0] using hy (l+1) (by omega)
      have ha := initial_approx hA hc hx hX hY (he i h0)
      have hl := (depth_le hx 1).mono fun n hn => hn.trans (S.x_le i n)
      rw [add_comm j 1, depth_add]
      exact approximate_rates hA hc (depth_top hx 1) hl ha (by omega)
  · have hw : S.width i = S.d i := ite_eq_right h0
    have ha (l : ℕ) (hl : l < S.d i) : Approx S.M (S.evaluate A) (S.x i) (alpha A (S.x i) l) := by
      apply Approx.exact
      simpa [raw,h0] using hy l (by omega)
    exact approximate_rates hA hc hx (Eventually.of_forall (S.x_le i)) ha (by omega)

end Stage
end KneserFinite
