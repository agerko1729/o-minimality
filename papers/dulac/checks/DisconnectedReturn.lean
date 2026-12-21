module

public import DisconnectedReturn.Marks
public import DisconnectedReturn.References
public import DulacOmin.Focus
public import DulacOmin.ReturnDefinable
public import Wilkie.CharbonnelSection5ElementaryInputs

@[expose] public section

/-!
# First returns to disconnected targets

First fix a linear focus and vary the second point of a two-point target.
Then vary the field while keeping two compact transverse segments fixed.
Finally use open segments and moving points in their interiors. Each
example uses the first-return predicate of the positive theorem.
The imports prove the marked-return criterion and the fixed case,
and distinguish unmarked from marked returns by a quintic example.
-/

set_option autoImplicit false
noncomputable section
open Set Dulac Dulac.Surface Hilbert16.Interior.Bridge
namespace DulacOmin.Focus

def twoPoint : Set (ℝ × Plane) := {w | w.2 = (1, 0) ∨ w.2 = (w.1, 0)}

theorem twoPoint_definable (T : Set Atom) : Definable T twoPoint := by
  let p := DefMap.var (T := T) (X := ℝ × Plane)
  exact (Returns.plane_eq p.snd (DefMap.const (1, 0))).union
    (Returns.plane_eq p.snd (p.fst.pair (DefMap.const 0)))

private theorem hit_radius {x t : ℝ} (hx : 0 < x) (he : trajectory 1 t = (x, 0)) :
    Real.exp t = x := by
  have h : trajectory 1 t ∈ axis := he.symm ▸ (show (x, 0) ∈ axis from ⟨hx, rfl⟩)
  obtain ⟨n, rfl⟩ := (trajectory_hit zero_lt_one).mp h
  rw [trajectory_time, one_mul] at he
  exact congrArg Prod.fst he

/-- The diagonal slice of the actual first-return relation, with the whole
complement allowed in the open time interval. -/
theorem twoPoint_iff {x : ℝ} (hx : 0 < x) :
    (x, (1, 0), (x, 0)) ∈ Returns.returns (fun w => field w.2) twoPoint twoPointᶜ ↔
      Runs field (Cone.regular field univ) (1, 0) (x, 0) := by
  constructor
  · rintro ⟨_, _, t, γ, h, h₀, ht⟩
    exact ⟨t, γ, h.lt, h₀, ht, fun s hs => ⟨h.deriv s hs, mem_univ _, h.regular s hs⟩⟩
  rintro ⟨t, γ, ht, h₀, h₁, h⟩
  have hu := unique h₀ (fun s hs => (h s hs).1)
  have he := hit_radius hx ((hu (right_mem_Icc.mpr ht.le)).symm.trans h₁)
  refine ⟨Or.inl rfl, Or.inr rfl, t, γ, ⟨ht, fun s hs => (h s hs).1,
    fun s hs => (h s hs).2.2, ?_⟩, h₀, h₁⟩
  intro s hs
  change ¬ (γ s = (1, 0) ∨ γ s = (x, 0))
  rw [hu ⟨hs.1.le, hs.2.le⟩]
  rintro (hA | hB)
  · have hz := (hit_radius zero_lt_one hA).trans Real.exp_zero.symm
    exact hs.1.ne' (Real.exp_injective hz)
  · exact hs.2.ne (Real.exp_injective ((hit_radius hx hB).trans he.symm))

theorem twoPoint_not_definable {T : Set Atom} (ho : OMinimal T) :
    ¬ Definable T (Returns.returns (fun w => field w.2) twoPoint twoPointᶜ) := by
  intro hd
  let p := DefMap.var (T := T) (X := ℝ)
  have hs : Definable T
      {x : ℝ | 0 < x ∧ (x, (1, 0), (x, 0)) ∈
        Returns.returns (fun w => field w.2) twoPoint twoPointᶜ} :=
    Definable.positive.inter
      ((p.pair ((DefMap.const (1, 0)).pair (p.pair (DefMap.const 0)))).test hd)
  have he : {x : ℝ | 0 < x ∧ (x, (1, 0), (x, 0)) ∈
      Returns.returns (fun w => field w.2) twoPoint twoPointᶜ} = returns :=
    Set.ext fun _ => and_congr_right fun hx => twoPoint_iff hx
  rw [he] at hs
  exact returns_not_tame (ho _ hs)

/-! ## Fixed transverse segments -/

def family (w : ℝ × Plane) : Plane :=
  (w.1 * w.2.1 - w.2.2, w.2.1 + w.1 * w.2.2)

private theorem family_analytic (a : ℝ) (z : Plane) : AnalyticAt ℝ family (a,z) := by
  have hp : AnalyticAt ℝ (fun w : ℝ × Plane => w.1) (a,z) := analyticAt_fst
  have hx : AnalyticAt ℝ (fun w : ℝ × Plane => w.2.1) (a,z) :=
    analyticAt_fst.comp_of_eq analyticAt_snd rfl
  have hy : AnalyticAt ℝ (fun w : ℝ × Plane => w.2.2) (a,z) :=
    analyticAt_snd.comp_of_eq analyticAt_snd rfl
  exact ((hp.mul hx).sub hy).prod (hx.add (hp.mul hy))

def sections : Set (ℝ × Plane) :=
  {w | (w.2.1 ∈ Icc (1/2) 1 ∨ w.2.1 ∈ Icc 2 3) ∧ w.2.2 = 0}

theorem sections_transverse {w : ℝ × Plane} (hw : w ∈ sections) :
    1/2 ≤ (family w).2 := by
  rcases hw with ⟨h | h, he⟩ <;> simp [family, he] <;> linarith [h.1]

theorem sections_definable (T : Set Atom) : Definable T sections := by
  let p := DefMap.var (T := T) (X := ℝ × Plane)
  have hh (c d : ℝ) : Definable T {w : ℝ × Plane | w.2.1 ∈ Icc c d} := by
    have h : Definable T {w : ℝ × Plane | ¬ w.2.1 < c ∧ ¬ d < w.2.1} :=
      (p.snd.fst.less (DefMap.const c)).compl.inter ((DefMap.const d).less p.snd.fst).compl
    simpa only [not_lt, mem_Icc] using h
  exact ((hh (1/2) 1).union (hh 2 3)).inter (p.snd.snd.test Definable.origin)

private def spiral (a t : ℝ) : Plane :=
  (Real.exp (a*t) * Real.cos t, Real.exp (a*t) * Real.sin t)

private theorem spiral_deriv (a t : ℝ) :
    HasDerivAt (spiral a) (family (a,spiral a t)) t := by
  have h := ((hasDerivAt_id t).const_mul a).exp
  refine ((h.mul (Real.hasDerivAt_cos t)).prodMk (h.mul (Real.hasDerivAt_sin t))).congr_deriv ?_
  ext <;> simp [family, spiral] <;> ring

private theorem spiral_regular (a t : ℝ) : family (a,spiral a t) ≠ 0 := by
  intro he
  let z := spiral a t
  have h₁ : a*z.1 - z.2 = 0 := congrArg Prod.fst he
  have h₂ : z.1 + a*z.2 = 0 := congrArg Prod.snd he
  have hh : (1 + a^2) * z.1 = 0 := by linear_combination a * h₁ + h₂
  have hx := (mul_eq_zero.mp hh).resolve_left (by positivity)
  have hy : z.2 = 0 := by rw [hx] at h₁; linarith
  have hc := (mul_eq_zero.mp hx).resolve_left (Real.exp_ne_zero _)
  have hs := (mul_eq_zero.mp hy).resolve_left (Real.exp_ne_zero _)
  simpa [hc, hs] using Real.sin_sq_add_cos_sq t

private theorem spiral_axis {a t : ℝ} (hh : spiral a t ∈ axis) :
    (∃ n, time n = t) ∧ (spiral a t).1 = Real.exp (a*t) := by
  have hs := (mul_eq_zero.mp hh.2).resolve_left (Real.exp_ne_zero _)
  have hc : 0 < Real.cos t := pos_of_mul_pos_right hh.1 (Real.exp_pos _).le
  have he := (Real.sin_eq_zero_iff_cos_eq.mp hs).resolve_right (by linarith)
  exact ⟨(Real.cos_eq_one_iff t).mp he, by simp [spiral, he]⟩

/-- The inlet and outlet are fixed, as are the two transverse segments. -/
theorem sections_iff {a : ℝ} (ha : 0 < a) :
    (a, (1, 0), (2, 0)) ∈ Returns.returns family sections sectionsᶜ ↔
      ∃ n : ℤ, 0 < n ∧ a = Real.log 2 / time n := by
  have start : spiral a 0 = (1, 0) := by simp [spiral]
  constructor
  · rintro ⟨_, _, t, γ, h, h₀, ht⟩
    have hu := GermFlow.Solution.unique (F := family) (c := a)
      (fun s hs => ⟨h.deriv s hs, family_analytic a _⟩)
      (fun s _ => ⟨spiral_deriv a s, family_analytic a _⟩) (h₀.trans start.symm)
    have he : spiral a t = (2,0) := (hu (right_mem_Icc.mpr h.lt.le)).symm.trans ht
    obtain ⟨⟨n, rfl⟩, hh⟩ := spiral_axis
      (he.symm ▸ (show ((2,0) : Plane) ∈ axis from ⟨by norm_num, rfl⟩))
    refine ⟨n, time_pos.mp h.lt, (eq_div_iff h.lt.ne').mpr ?_⟩
    exact Real.exp_injective (hh.symm.trans ((congrArg Prod.fst he).trans
      (Real.exp_log (by norm_num)).symm))
  rintro ⟨n, hn, he⟩
  have hT := time_pos.mpr hn
  have hR : Real.exp (a * time n) = 2 := by
    rw [(eq_div_iff hT.ne').mp he, Real.exp_log (by norm_num)]
  have hc : Real.cos (time n) = 1 := Real.cos_int_mul_two_pi n
  have hs := Real.sin_eq_zero_iff_cos_eq.mpr (.inl hc)
  refine ⟨by norm_num [sections], by norm_num [sections], time n, spiral a,
    ⟨hT, fun s _ => spiral_deriv a s, fun s _ => spiral_regular a s, ?_⟩,
    start, by simp [spiral, hR, hc, hs]⟩
  rintro s ht ⟨hh, hy⟩
  have hx : 0 < (spiral a s).1 := by rcases hh with h | h <;> linarith [h.1]
  have hz := (spiral_axis ⟨hx, hy⟩).2
  have hlo : 1 < Real.exp (a*s) := Real.one_lt_exp_iff.mpr (mul_pos ha ht.1)
  have hhi : Real.exp (a*s) < 2 := hR ▸ Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht.2 ha)
  rcases hh with h | h
  · exact (hz.symm ▸ hlo).not_ge h.2
  · exact (hz.symm ▸ hhi).not_ge h.1

theorem sections_not_definable {T : Set Atom} (ho : OMinimal T) :
    ¬ Definable T (Returns.returns family sections sectionsᶜ) := by
  intro hd
  let p := DefMap.var (T := T) (X := ℝ)
  have hs : Definable T
      {a : ℝ | 0 < a ∧ (a, (1, 0), (2, 0)) ∈ Returns.returns family sections sectionsᶜ} :=
    Definable.positive.inter ((p.pair (DefMap.const ((1,0),(2,0)))).test hd)
  let g := fun n : ℤ => Real.log 2 / time n
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hi : Function.Injective g := by
    intro m n he
    have h : (time m)⁻¹ = (time n)⁻¹ := mul_left_cancel₀ hl.ne' he
    exact Int.cast_injective (mul_right_cancel₀ Real.two_pi_pos.ne' (inv_injective h))
  have he : {a : ℝ | 0 < a ∧ (a, (1, 0), (2, 0)) ∈
      Returns.returns family sections sectionsᶜ} = g '' Ioi 0 := by
    ext a
    constructor
    · rintro ⟨ha, hr⟩
      obtain ⟨n, hn, hh⟩ := (sections_iff ha).mp hr
      exact ⟨n, hn, hh.symm⟩
    rintro ⟨n, hn, rfl⟩
    have hpos : 0 < g n := div_pos hl (time_pos.mpr hn)
    exact ⟨hpos, (sections_iff hpos).mpr ⟨n, hn, rfl⟩⟩
  rw [he] at hs
  have hc := (Set.to_countable (Ioi (0 : ℤ))).image g
  have hf := (ho _ hs).finite_of_interior_eq_empty (interior_eq_empty_iff_dense_compl.mpr
    (hc.dense_compl ℝ))
  exact Set.Ioi_infinite 0 (hf.of_finite_image hi.injOn)

/-! ## Returns between interior points of fixed open sections -/

def openSections : Set (ℝ × Plane) :=
  {w | (w.2.1 ∈ Ioo (1/2) 1 ∨ w.2.1 ∈ Ioo 2 3) ∧ w.2.2 = 0}

theorem openSections_semialgebraic : ∃ p q : Polynomial ℝ, openSections =
    {w | (0 < p.eval w.2.1 ∨ 0 < q.eval w.2.1) ∧ w.2.2 = 0} := by
  let band (c d : ℝ) := (Polynomial.X - Polynomial.C c) * (Polynomial.C d - Polynomial.X)
  have he (c d : ℝ) (h : c < d) (x : ℝ) : 0 < (band c d).eval x ↔ x ∈ Ioo c d := by
    simp only [band, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_pos_iff, sub_pos, sub_neg, mem_Ioo]
    exact or_iff_left (fun ⟨h₁,h₂⟩ => (h₂.trans h₁).not_ge h.le)
  refine ⟨band (1/2) 1, band 2 3, ?_⟩
  ext w
  simp only [openSections, mem_ofPred_eq, he (1/2) 1 (by norm_num), he 2 3 (by norm_num)]

theorem openSections_definable (T : Set Atom) : Definable T openSections := by
  let p := DefMap.var (T := T) (X := ℝ × Plane)
  have hh (c d : ℝ) : Definable T {w : ℝ × Plane | w.2.1 ∈ Ioo c d} :=
    ((DefMap.const c).less p.snd.fst).inter (p.snd.fst.less (DefMap.const d))
  exact ((hh (1/2) 1).union (hh 2 3)).inter (p.snd.snd.test Definable.origin)

theorem openSections_transverse {w : ℝ × Plane} (hw : w ∈ openSections) :
    1/2 < (family w).2 := by
  rcases hw with ⟨h | h, he⟩ <;> simp [family, he] <;> linarith [h.1]

def mismatch (n : ℤ) (a : ℝ) := (1-a) * Real.exp (a * time n) - (2+a)

private theorem turn_large {n : ℤ} (hn : 0 < n) : 6 < time n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n from hn)
  exact lt_of_lt_of_le (by linarith [Real.pi_gt_three]) (le_mul_of_one_le_left Real.two_pi_pos.le h)

/-- Each intervening crossing is strictly in the gap between the sections. -/
private theorem skips {a : ℝ} (ha : a ∈ Ioo 0 (1/2))
    {n k : ℤ} (endpt : (1-a) * Real.exp (a * time n) = 2+a) (hk : time k ∈ Ioo 0 (time n)) :
    (1-a) * Real.exp (a * time k) ∈ Ioo 1 2 := by
  have grow (j : ℤ) (hj : 0 < time j) : 1 + 6*a < Real.exp (a * time j) := by
    have := mul_lt_mul_of_pos_left (turn_large (time_pos.mp hj)) ha.1
    linarith [Real.add_one_le_exp (a * time j)]
  have hkn : time k + time (n-k) = time n := by simp only [time, Int.cast_sub]; ring
  have he : (1-a) * Real.exp (a * time k) * Real.exp (a * time (n-k)) = 2+a := by
    rw [mul_assoc, ← Real.exp_add, ← mul_add, hkn, endpt]
  constructor
  · have := mul_lt_mul_of_pos_left (grow k hk.1) (show 0 < 1-a by linarith [ha.2])
    nlinarith [ha.1, ha.2]
  by_contra! h
  have hb := mul_le_mul_of_nonneg_right h (Real.exp_pos (a * time (n-k))).le
  rw [he] at hb
  linarith [grow (n-k) (by linarith [hk.2]), ha.1]

theorem openSections_iff {a : ℝ} (ha : a ∈ Ioo 0 (1/2)) :
    (a, (1-a, 0), (2+a, 0)) ∈ Returns.returns family openSections openSectionsᶜ ↔
      ∃ n : ℤ, 0 < n ∧ mismatch n a = 0 := by
  let u := fun t => (1-a) • spiral a t
  have pos : 0 < 1-a := by linarith [ha.2]
  have start : u 0 = (1-a, 0) := by simp [u, spiral]
  have lin (t : ℝ) : family (a, u t) = (1-a) • family (a, spiral a t) := by
    ext <;> simp [family, u] <;> ring
  have der (t : ℝ) : HasDerivAt u (family (a, u t)) t := by
    rw [lin]; exact (spiral_deriv a t).const_smul (1-a)
  have hit (t : ℝ) (h : u t ∈ axis) :
      (∃ n, time n = t) ∧ (u t).1 = (1-a) * Real.exp (a*t) := by
    obtain ⟨hn, he⟩ := spiral_axis (show spiral a t ∈ axis from
      ⟨pos_of_mul_pos_right h.1 pos.le, (mul_eq_zero.mp h.2).resolve_left pos.ne'⟩)
    exact ⟨hn, congrArg ((1-a) * ·) he⟩
  constructor
  · rintro ⟨_, _, t, γ, h, h₀, ht⟩
    have hu := GermFlow.Solution.unique (F := family) (c := a)
      (fun s hs => ⟨h.deriv s hs, family_analytic a _⟩)
      (fun s _ => ⟨der s, family_analytic a _⟩) (h₀.trans start.symm)
    have he : u t = (2+a, 0) := (hu (right_mem_Icc.mpr h.lt.le)).symm.trans ht
    obtain ⟨⟨n, rfl⟩, hh⟩ := hit t (by rw [he]; exact ⟨by linarith [ha.1], rfl⟩)
    exact ⟨n, time_pos.mp h.lt, sub_eq_zero.mpr (hh.symm.trans (congrArg Prod.fst he))⟩
  rintro ⟨n, hn, he⟩
  have he' : (1-a) * Real.exp (a * time n) = 2+a := sub_eq_zero.mp he
  have hc : Real.cos (time n) = 1 := Real.cos_int_mul_two_pi n
  have hs := Real.sin_eq_zero_iff_cos_eq.mpr (.inl hc)
  refine ⟨⟨.inl ?_, rfl⟩, ⟨.inr ?_, rfl⟩, time n, u,
    ⟨time_pos.mpr hn, fun s _ => der s, ?_, ?_⟩, start, by simp [u, spiral, hc, hs, he']⟩
  · exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
  · exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · intro s _; rw [lin]; exact smul_ne_zero pos.ne' (spiral_regular a s)
  rintro s ht ⟨hh, hy⟩
  have hx : 0 < (u s).1 := by rcases hh with h | h <;> linarith [h.1]
  obtain ⟨⟨k, rfl⟩, hr⟩ := hit s ⟨hx, hy⟩
  have hg := skips ha he' ht
  rcases hh with h | h <;> linarith [hg.1, hg.2, h.1, h.2]

private theorem unique_root {n : ℤ} (hn : 0 < n) :
    ∃! a : ℝ, a ∈ Ioo 0 (1/2) ∧ mismatch n a = 0 := by
  have ht := turn_large hn
  have der (a : ℝ) : HasDerivAt (mismatch n)
      (Real.exp (a*time n) * ((1-a)*time n-1) - 1) a := by
    refine ((((hasDerivAt_const a 1).sub (hasDerivAt_id a)).mul
      ((hasDerivAt_id a).mul_const (time n)).exp).sub
      ((hasDerivAt_const a 2).add (hasDerivAt_id a))).congr_deriv ?_
    simp; ring
  have hc : ContinuousOn (mismatch n) (Icc 0 (1/2)) :=
    fun a _ => (der a).continuousAt.continuousWithinAt
  have hm : StrictMonoOn (mismatch n) (Icc 0 (1/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    intro a hx
    obtain ⟨h₀,h₁⟩ := interior_subset hx
    rw [(der a).deriv]
    have he : 1 ≤ Real.exp (a*time n) := Real.one_le_exp_iff.mpr (mul_nonneg h₀ (by linarith))
    have hp : 2 < (1-a)*time n-1 := by nlinarith
    nlinarith
  have hh : 0 < mismatch n (1/2) := by
    have he : 5/2 < Real.exp (time n/4) := by linarith [Real.add_one_le_exp (time n/4)]
    rw [mismatch, show 1/2*time n = time n/4 + time n/4 by ring, Real.exp_add]
    nlinarith
  obtain ⟨a, ha, he⟩ := intermediate_value_Ioo (by norm_num) hc
    (show 0 ∈ Ioo (mismatch n 0) (mismatch n (1/2)) from ⟨by norm_num [mismatch], hh⟩)
  exact ⟨a, ⟨ha, he⟩, fun b hb =>
    hm.injOn (Ioo_subset_Icc_self hb.1) (Ioo_subset_Icc_self ha) (hb.2.trans he.symm)⟩

def openSlice : Set ℝ :=
  {a | a ∈ Ioo 0 (1/2) ∧ (a, (1-a, 0), (2+a, 0)) ∈ Returns.returns family openSections openSectionsᶜ}

theorem openSections_countably_infinite : openSlice.Countable ∧ openSlice.Infinite := by
  choose! g hg hu using fun (n : ℤ) (hn : 0 < n) => unique_root hn
  have hinj : InjOn g (Ioi 0) := by
    intro m hm n hn he
    obtain ⟨ha,h₁⟩ := hg m hm
    have h₂ := (hg n hn).2
    rw [← he] at h₂
    have hx : 1-g m ≠ 0 := by linarith [ha.2]
    have ht := Real.exp_injective (mul_left_cancel₀ hx ((sub_eq_zero.mp h₁).trans
      (sub_eq_zero.mp h₂).symm))
    exact Int.cast_injective (mul_right_cancel₀ Real.two_pi_pos.ne' (mul_left_cancel₀ ha.1.ne' ht))
  have he : openSlice = g '' Ioi 0 := by
    ext a
    constructor
    · rintro ⟨ha, hr⟩
      obtain ⟨n, hn, hh⟩ := (openSections_iff ha).mp hr
      exact ⟨n, hn, (hu n hn a ⟨ha,hh⟩).symm⟩
    rintro ⟨n, hn, rfl⟩
    obtain ⟨ha,hh⟩ := hg n hn
    exact ⟨ha, (openSections_iff ha).mpr ⟨n,hn,hh⟩⟩
  rw [he]
  exact ⟨(Set.to_countable _).image g, fun hf => Set.Ioi_infinite 0 (hf.of_finite_image hinj)⟩

theorem openSections_not_definable {T : Set Atom} (ho : OMinimal T) :
    ¬ Definable T (Returns.returns family openSections openSectionsᶜ) := by
  intro hd
  let p := DefMap.var (T := T) (X := ℝ)
  have hi := ((DefMap.const 1).sub p).pair (DefMap.const (0 : ℝ))
  have hj := ((DefMap.const 2).add p).pair (DefMap.const (0 : ℝ))
  have hs : Definable T openSlice :=
    (Definable.positive.inter (p.less (DefMap.const (1/2)))).inter ((p.pair (hi.pair hj)).test hd)
  obtain ⟨hc,hf⟩ := openSections_countably_infinite
  exact hf ((ho _ hs).finite_of_interior_eq_empty (interior_eq_empty_iff_dense_compl.mpr
    (hc.dense_compl ℝ)))

end DulacOmin.Focus

#print axioms DulacOmin.Focus.twoPoint_definable
#print axioms DulacOmin.Focus.twoPoint_not_definable
#print axioms DulacOmin.Focus.sections_definable
#print axioms DulacOmin.Focus.sections_transverse
#print axioms DulacOmin.Focus.sections_iff
#print axioms DulacOmin.Focus.sections_not_definable
#print axioms DulacOmin.Focus.openSections_semialgebraic
#print axioms DulacOmin.Focus.openSections_definable
#print axioms DulacOmin.Focus.openSections_transverse
#print axioms DulacOmin.Focus.openSections_iff
#print axioms DulacOmin.Focus.openSections_countably_infinite
#print axioms DulacOmin.Focus.openSections_not_definable
