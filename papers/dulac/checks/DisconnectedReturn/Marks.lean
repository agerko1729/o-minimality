module

public import DulacOmin.Focus
public import DulacOmin.ReturnDefinable
public import Wilkie.CharbonnelSection5ElementaryInputs

@[expose] public section

/-!
# Marking a return can destroy uniform definability

In this polynomial family the radius increases and the angular velocity
changes sign. The angular displacement from radius one to radius two is
zero for every positive parameter. At radius √2 it is minus the reciprocal
of the parameter. We use the actual return predicates throughout.
-/

noncomputable section
open Set Dulac Dulac.Surface Hilbert16.Interior.Bridge
namespace DulacOmin.Opposed

def square (z : Plane) : ℝ := z.1*z.1 + z.2*z.2
def speed (s : ℝ) : ℝ := s*(2*s-5)
def field (w : ℝ × Plane) : Plane :=
  (w.1*w.2.1 - speed (square w.2)*w.2.2, w.1*w.2.2 + speed (square w.2)*w.2.1)

def target : Set (ℝ × Plane) := {w | 0 < w.1 ∧ (w.2 = (1,0) ∨ w.2 = (2,0))}

theorem field_definable (T : Set Atom) : DefMap T univ field := by
  let p := DefMap.var (T := T) (X := ℝ × Plane)
  let x := p.snd.fst
  let y := p.snd.snd
  let s := (x.smul x).add (y.smul y)
  let v := s.smul (((DefMap.const (2:ℝ)).smul s).sub (DefMap.const 5))
  exact ((p.fst.smul x).sub (v.smul y)).pair ((p.fst.smul y).add (v.smul x))

theorem target_definable (T : Set Atom) : Definable T target := by
  let p := DefMap.var (T := T) (X := ℝ × Plane)
  exact (p.fst.test Definable.positive).inter ((Returns.plane_eq p.snd (DefMap.const (1,0))).union
    (Returns.plane_eq p.snd (DefMap.const (2,0))))

private theorem analytic (w : ℝ × Plane) : AnalyticAt ℝ field w := by
  have p : AnalyticAt ℝ (fun z : ℝ × Plane => z.1) w := analyticAt_fst
  have x : AnalyticAt ℝ (fun z : ℝ × Plane => z.2.1) w :=
    analyticAt_fst.comp_of_eq analyticAt_snd rfl
  have y : AnalyticAt ℝ (fun z : ℝ × Plane => z.2.2) w :=
    analyticAt_snd.comp_of_eq analyticAt_snd rfl
  have s := (x.mul x).add (y.mul y)
  have v : AnalyticAt ℝ (fun z : ℝ × Plane => speed (square z.2)) w :=
    s.mul ((analyticAt_const.mul s).sub analyticAt_const)
  exact ((p.mul x).sub (v.mul y)).prod ((p.mul y).add (v.mul x))

private def angle (a r : ℝ) := (r*r-1)*(r*r-4)/(2*a)
private def point (a r : ℝ) : Plane := (r*Real.cos (angle a r), r*Real.sin (angle a r))
private def orbit (a c t : ℝ) := point a (c*Real.exp (a*t))

private theorem size (a r : ℝ) : square (point a r) = r*r := by
  unfold square point
  linear_combination r*r * Real.sin_sq_add_cos_sq (angle a r)

private theorem radius {a r x : ℝ} (hr : 0 < r) (hx : 0 < x) (he : point a r = (x,0)) :
    r = x := by
  have h := size a r
  rw [he] at h
  simp only [square, mul_zero, add_zero] at h
  nlinarith

private theorem der {a : ℝ} (ha : 0 < a) (c t : ℝ) :
    HasDerivAt (orbit a c) (field (a, orbit a c t)) t := by
  let r := fun u : ℝ => c * Real.exp (a*u)
  have h : HasDerivAt r (a*r t) t := by
    refine ((((hasDerivAt_id t).const_mul a).exp).const_mul c).congr_deriv ?_
    dsimp [r]; ring
  have q := h.mul h
  have j : HasDerivAt (fun u => angle a (r u)) (speed (r t*r t)) t := by
    refine (((q.sub_const 1).mul (q.sub_const 4)).div_const (2*a)).congr_deriv ?_
    dsimp [speed]; field_simp; ring
  refine ((h.mul j.cos).prodMk (h.mul j.sin)).congr_deriv ?_
  simp only [field, orbit, size]
  ext <;> dsimp [point, r] <;> ring

private theorem regular {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    field (a,point a r) ≠ 0 := by
  let z := point a r
  intro he
  have h : a*square z = 0 := by
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    dsimp [field, square, z] at *
    linear_combination (point a r).1 * hx + (point a r).2 * hy
  rw [size] at h
  exact (mul_pos ha (mul_pos hr hr)).ne' h

private theorem unique {a c t : ℝ} {γ : ℝ → Plane} (ha : 0 < a)
    (h : Returns.Segment (fun z => field (a,z)) (sliceAt targetᶜ a) γ 0 t)
    (hs : γ 0 = orbit a c 0) : EqOn γ (orbit a c) (Icc 0 t) :=
  GermFlow.Solution.unique (F := field) (c := a)
    (fun u hu => ⟨h.deriv u hu, analytic _⟩) (fun u _ => ⟨der ha c u, analytic _⟩) hs

private theorem at_time {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    orbit a 1 (Real.log x / a) = point a x := by
  rw [orbit, one_mul, mul_div_cancel₀ _ ha.ne', Real.exp_log hx]

private theorem arc {a : ℝ} (ha : 0 < a) :
    Returns.Segment (fun z => field (a,z)) (sliceAt targetᶜ a) (orbit a 1) 0 (Real.log 2 / a) ∧
    orbit a 1 0 = (1,0) ∧ orbit a 1 (Real.log 2 / a) = (2,0) := by
  refine ⟨⟨div_pos (Real.log_pos (by norm_num)) ha, fun t _ => der ha 1 t,
    fun t _ => regular ha (by positivity), ?_⟩, by simp [orbit, point, angle], ?_⟩
  · rintro t ht ⟨_, h | h⟩
    · have := radius (by positivity) zero_lt_one h
      linarith [Real.one_lt_exp_iff.mpr (mul_pos ha ht.1)]
    have := radius (by positivity) (by norm_num) h
    have hi := Real.exp_lt_exp.mpr ((lt_div_iff₀ ha).mp ht.2)
    rw [mul_comm t, Real.exp_log (by norm_num)] at hi
    linarith
  rw [at_time ha (by norm_num)]
  norm_num [point, angle]

theorem returns_iff (a : ℝ) (x y : Plane) :
    (a,x,y) ∈ Returns.returns field target targetᶜ ↔ 0 < a ∧ x = (1,0) ∧ y = (2,0) := by
  constructor
  · rintro ⟨⟨ha,hx⟩,⟨_,hy⟩,t,γ,h,h₀,h₁⟩
    have start : γ 0 = orbit a x.1 0 := by
      rw [h₀]; rcases hx with rfl | rfl <;> norm_num [orbit, point, angle]
    have hu := ((unique ha h start) (right_mem_Icc.mpr h.lt.le)).symm.trans h₁
    have hp := Real.one_lt_exp_iff.mpr (mul_pos ha h.lt)
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · have := radius (by positivity) zero_lt_one hu
      linarith
    · exact ⟨ha,rfl,rfl⟩
    all_goals have := radius (by positivity) (by norm_num) hu; linarith
  rintro ⟨ha,rfl,rfl⟩
  exact ⟨⟨ha,.inl rfl⟩, ⟨ha,.inr rfl⟩, _, _, arc ha⟩

theorem returns_definable (T : Set Atom) : Definable T (Returns.returns field target targetᶜ) := by
  have he : Returns.returns field target targetᶜ =
      {w | 0 < w.1 ∧ w.2.1 = (1,0) ∧ w.2.2 = (2,0)} := Set.ext fun w => returns_iff _ _ _
  rw [he]
  let p := DefMap.var (T := T) (X := ℝ × Plane × Plane)
  exact (p.fst.test Definable.positive).inter ((Returns.plane_eq p.snd.fst (DefMap.const (1,0))).inter
    (Returns.plane_eq p.snd.snd (DefMap.const (2,0))))

theorem marked_iff {a : ℝ} (ha : 0 < a) :
    ((a,(1,0),(2,0)),(Real.sqrt 2,0)) ∈ Returns.markedReturns field target targetᶜ ↔
      ∃ n : ℤ, 0 < n ∧ a = (Focus.time n)⁻¹ := by
  have hr : 0 < Real.sqrt 2 := by positivity
  have he : angle a (Real.sqrt 2) = -a⁻¹ := by
    rw [angle, Real.mul_self_sqrt (by norm_num)]
    ring
  have ⟨h,h₀,h₁⟩ := arc ha
  constructor
  · rintro ⟨_,_,t,γ,hg,hs,_,u,hu,hz⟩
    have hit := (unique ha hg (hs.trans h₀.symm) hu).symm.trans hz
    have hh := radius (by positivity) hr hit
    rw [orbit, hh, point, he, Real.cos_neg] at hit
    have hc : Real.cos a⁻¹ = 1 := mul_left_cancel₀ hr.ne'
      ((congrArg Prod.fst hit).trans (mul_one _).symm)
    obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp hc
    change Focus.time n = a⁻¹ at hn
    exact ⟨n, Focus.time_pos.mp (hn.symm ▸ inv_pos.mpr ha), by rw [hn, inv_inv]⟩
  rintro ⟨n,_,hn⟩
  refine ⟨⟨ha,.inl rfl⟩, ⟨ha,.inr rfl⟩, _, _, h,h₀,h₁, Real.log (Real.sqrt 2) / a, ?_, ?_⟩
  · rw [Real.log_sqrt (by norm_num)]
    have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    exact ⟨by positivity, (div_le_div_iff_of_pos_right ha).mpr (by linarith)⟩
  have hc : Real.cos (-a⁻¹) = 1 := by
    rw [Real.cos_neg, hn, inv_inv]
    exact Real.cos_int_mul_two_pi n
  rw [at_time ha hr, point, he, hc, Real.sin_eq_zero_iff_cos_eq.mpr (.inl hc)]
  simp

theorem marked_not_definable {T : Set Atom} (ho : OMinimal T) :
    ¬ Definable T (Returns.markedReturns field target targetᶜ) := by
  intro hd
  let p := DefMap.var (T := T) (X := ℝ)
  have hs : Definable T {a : ℝ | 0 < a ∧ ((a,(1,0),(2,0)),(Real.sqrt 2,0)) ∈
      Returns.markedReturns field target targetᶜ} :=
    Definable.positive.inter
      (((p.pair (DefMap.const ((1,0),(2,0)))).pair (DefMap.const (Real.sqrt 2,0))).test hd)
  let g := fun n : ℤ => (Focus.time n)⁻¹
  have hi : Function.Injective g := fun _ _ he =>
    Int.cast_injective (mul_right_cancel₀ Real.two_pi_pos.ne' (inv_injective he))
  have he : {a : ℝ | 0 < a ∧ ((a,(1,0),(2,0)),(Real.sqrt 2,0)) ∈
      Returns.markedReturns field target targetᶜ} = g '' Ioi 0 := by
    ext a
    constructor
    · rintro ⟨ha,hh⟩
      obtain ⟨n,hn,rfl⟩ := (marked_iff ha).mp hh
      exact ⟨n,hn,rfl⟩
    rintro ⟨n,hn,rfl⟩
    have hpos := inv_pos.mpr (Focus.time_pos.mpr hn)
    exact ⟨hpos, (marked_iff hpos).mpr ⟨n,hn,rfl⟩⟩
  rw [he] at hs
  have hc := (Set.to_countable (Ioi (0 : ℤ))).image g
  have hf := (ho _ hs).finite_of_interior_eq_empty (interior_eq_empty_iff_dense_compl.mpr
    (hc.dense_compl ℝ))
  exact Set.Ioi_infinite 0 (hf.of_finite_image hi.injOn)

end DulacOmin.Opposed
