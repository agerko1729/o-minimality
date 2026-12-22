import PlaneBezout
import Mathlib.Algebra.MvPolynomial.PDeriv
import SharpPeriods.Legendre
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Zeros on one branch of the real Legendre test curve

For Lh = (u h')' - v h, take Lf = 0 and Lg = R on an interval where
u and f never vanish. Theorem 2.4 uses g = y/q on one branch of the
algebraic test curve. The results here apply to *every* real level c.
After the one-interval proof, we differentiate along the polynomial
curve. Bézout bounds the total number of residual zeros on any supplied
finite family of disjoint regular graphs. ImplicitGraphs and GraphCount
construct the family and bound its size.
-/

namespace LegendreComparison

open Set

structure Equation (I : Set ℝ) (u v f g R : ℝ → ℝ) : Prop where
  interval : I.OrdConnected
  u_ne : ∀ x ∈ I, u x ≠ 0
  f_ne : ∀ x ∈ I, f x ≠ 0
  df : ∀ x ∈ I, DifferentiableAt ℝ f x
  dg : ∀ x ∈ I, DifferentiableAt ℝ g x
  solution : ∀ x ∈ I, HasDerivAt (fun t => u t * deriv f t) (v x * f x) x
  residual : ∀ x ∈ I, HasDerivAt (fun t => u t * deriv g t) (v x * g x + R x) x

def level (I : Set ℝ) (f g : ℝ → ℝ) (c : ℝ) := {x ∈ I | g x = c * f x}

def zeros (I : Set ℝ) (R : ℝ → ℝ) := {x ∈ I | R x = 0}

private noncomputable def W (u f g : ℝ → ℝ) (x : ℝ) :=
  f x * (u x * deriv g x) - (u x * deriv f x) * g x

variable {I : Set ℝ} {u v f g R : ℝ → ℝ} {c : ℝ}

private theorem Equation.wronskian (h : Equation I u v f g R) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (W u f g) (f x * R x) x := by
  have a := ((h.df x hx).hasDerivAt.mul (h.residual x hx)).sub
    ((h.solution x hx).mul (h.dg x hx).hasDerivAt)
  have e : deriv f x * (u x * deriv g x) + f x * (v x * g x + R x) -
      ((v x * f x) * g x + (u x * deriv f x) * deriv g x) = f x * R x := by ring
  rw [← e]
  exact a

private theorem Equation.stationary (h : Equation I u v f g R) {x : ℝ} (hx : x ∈ I) :
    deriv (g / f) x = 0 ↔ W u f g x = 0 := by
  rw [((h.dg x hx).hasDerivAt.div (h.df x hx).hasDerivAt (h.f_ne x hx)).deriv]
  have e : W u f g x = u x * (deriv g x * f x - g x * deriv f x) := by
    unfold W
    ring
  rw [e]
  simp [h.f_ne x hx, h.u_ne x hx]

private theorem between {a b : ℝ} {F : ℝ → ℝ} (hI : I.OrdConnected)
    (hf : ∀ x ∈ I, DifferentiableAt ℝ F x) (ha : a ∈ I) (hb : b ∈ I)
    (hab : a < b) (he : F a = F b) :
    ∃ t ∈ I, deriv F t = 0 ∧ a < t ∧ t < b := by
  have H := hI.out ha hb
  obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_zero hab
    (fun x hx => (hf x (H hx)).continuousAt.continuousWithinAt) he
  exact ⟨t, H (Ioo_subset_Icc_self ht), ht', ht⟩

private theorem Equation.first (h : Equation I u v f g R) {a b : ℝ}
    (ha : a ∈ level I f g c) (hb : b ∈ level I f g c) (hab : a < b) :
    ∃ t ∈ zeros I (W u f g), a < t ∧ t < b := by
  have H (x : ℝ) (hx : x ∈ level I f g c) : (g / f) x = c :=
    (div_eq_iff (h.f_ne x hx.1)).2 hx.2
  obtain ⟨t, ht, hz, ht'⟩ := between h.interval
    (fun x hx => (h.dg x hx).div (h.df x hx) (h.f_ne x hx)) ha.1 hb.1 hab
    ((H a ha).trans (H b hb).symm)
  exact ⟨t, ⟨ht, (h.stationary ht).1 hz⟩, ht'⟩

private theorem Equation.second (h : Equation I u v f g R) {a b : ℝ}
    (ha : a ∈ zeros I (W u f g)) (hb : b ∈ zeros I (W u f g)) (hab : a < b) :
    ∃ t ∈ zeros I R, a < t ∧ t < b := by
  obtain ⟨t, ht, hz, ht'⟩ := between h.interval
    (fun x hx => (h.wronskian hx).differentiableAt) ha.1 hb.1 hab (ha.2.trans hb.2.symm)
  rw [(h.wronskian ht).deriv] at hz
  exact ⟨t, ⟨ht, (mul_eq_zero.mp hz).resolve_left (h.f_ne t ht)⟩, ht'⟩

-- Exclude an infinite level set before using ncard.
private theorem interleaved {S T : Set ℝ} (ht : T.Finite)
    (h : ∀ a ∈ S, ∀ b ∈ S, a < b → ∃ t ∈ T, a < t ∧ t < b) :
    S.Finite ∧ S.ncard ≤ T.ncard + 1 := by
  classical
  have bound (A : Set ℝ) (ha : A ⊆ S) (hf : A.Finite) : A.ncard ≤ T.ncard + 1 := by
    rw [ncard_eq_toFinset_card A hf, ncard_eq_toFinset_card T ht]
    refine Finset.card_le_of_interleaved fun a ha' b hb' hab _ => ?_
    obtain ⟨t, hmem, hab'⟩ := h a (ha (hf.mem_toFinset.mp ha')) b
      (ha (hf.mem_toFinset.mp hb')) hab
    exact ⟨t, ht.mem_toFinset.mpr hmem, hab'⟩
  have hs : S.Finite := by
    by_contra hn
    obtain ⟨A, hA, hfin, hcard⟩ := (show S.Infinite from hn).exists_subset_ncard_eq (T.ncard + 2)
    have hx := bound A hA hfin
    omega
  exact ⟨hs, bound S Subset.rfl hs⟩

def Count : Prop :=
  ∀ (I : Set ℝ) (u v f g R : ℝ → ℝ) (c : ℝ), Equation I u v f g R →
    (zeros I R).Finite → (level I f g c).Finite ∧ (level I f g c).ncard ≤ (zeros I R).ncard + 2

theorem counted : Count := by
  intro I u v f g R c h hs
  obtain ⟨hf, hb⟩ := interleaved hs (S := zeros I (W u f g)) (fun _ ha _ hd => h.second ha hd)
  obtain ⟨hg, hb'⟩ := interleaved hf (S := level I f g c) (fun _ ha _ hd => h.first ha hd)
  exact ⟨hg, by omega⟩

private theorem constant {F : ℝ → ℝ} (hI : I.OrdConnected)
    (he : ∀ x ∈ I, HasDerivAt F 0 x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : F a = F b := by
  have aux (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (h : a < b) : F a = F b := by
    have H := hI.out ha hb
    obtain ⟨t, _, hd⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) h
      (fun x hx => (he x (H hx)).continuousAt.continuousWithinAt)
      (fun x hx => he x (H (Ioo_subset_Icc_self hx)))
    have : F b - F a = 0 :=
      (div_eq_zero_iff.mp hd.symm).resolve_right (sub_ne_zero.mpr h.ne')
    exact (sub_eq_zero.mp this).symm
  rcases lt_trichotomy a b with h | rfl | h
  · exact aux a b ha hb h
  · rfl
  · exact (aux b a hb ha h).symm

def IdentityCase : Prop :=
  ∀ (I : Set ℝ) (u v f g R : ℝ → ℝ) (c : ℝ), Equation I u v f g R →
    (∀ x ∈ I, R x = 0) → level I f g c = I ∨ (level I f g c).Subsingleton

theorem identity_case : IdentityCase := by
  intro I u v f g R c h hR
  have dw (x : ℝ) (hx : x ∈ I) : HasDerivAt (W u f g) 0 x := by
    simpa [hR x hx] using h.wronskian hx
  by_cases hlevel : level I f g c = I
  · exact Or.inl hlevel
  right
  have aux {a b : ℝ} (ha : a ∈ level I f g c) (hb : b ∈ level I f g c)
      (hab : a < b) : False := by
    obtain ⟨t, ht, _⟩ := h.first ha hb hab
    have dr (x : ℝ) (hx : x ∈ I) : HasDerivAt (g / f) 0 x := by
      have hw : W u f g x = 0 := (constant h.interval dw hx ht.1).trans ht.2
      rw [← (h.stationary hx).2 hw]
      exact ((h.dg x hx).div (h.df x hx) (h.f_ne x hx)).hasDerivAt
    apply hlevel
    apply Subset.antisymm (fun _ hx => hx.1)
    intro x hx
    exact ⟨hx, (div_eq_iff (h.f_ne x hx)).1 ((constant h.interval dr hx ha.1).trans
      ((div_eq_iff (h.f_ne a ha.1)).2 ha.2))⟩
  intro a ha b hb
  rcases lt_trichotomy a b with hab | hab | hba
  · exact (aux ha hb hab).elim
  · exact hab
  · exact (aux hb ha hba).elim

/-!
## Substitution into the complete elliptic integral

The residual is defined by the differential operator. The first
conclusion for a branch assumes finitely many residual zeros. We
prove that estimate for polynomial test curves in the last section.
-/

open SharpPeriods.Legendre

noncomputable section

def oval (p : ℝ → ℝ) (x : ℝ) := 4 * K (p x)

def weight (p : ℝ → ℝ) (x : ℝ) := p x * (1 - p x) / deriv p x

def flux (p g : ℝ → ℝ) (x : ℝ) := weight p x * deriv g x

def residual (p g : ℝ → ℝ) (x : ℝ) := deriv (flux p g) x - deriv p x / 4 * g x

structure Branch (I : Set ℝ) (p q y : ℝ → ℝ) : Prop where
  interval : I.OrdConnected
  domain : IsOpen I
  range : ∀ x ∈ I, p x ∈ Ioo 0 1
  dp : ∀ x ∈ I, DifferentiableAt ℝ p x
  regular : ∀ x ∈ I, deriv p x ≠ 0
  q_ne : ∀ x ∈ I, q x ≠ 0
  quotient : ∀ x ∈ I, DifferentiableAt ℝ (y / q) x
  slope : ∀ x ∈ I, DifferentiableAt ℝ (flux p (y / q)) x

def intersections (I : Set ℝ) (p q y : ℝ → ℝ) (c : ℝ) :=
  {x ∈ I | y x = c * oval p x * q x}

variable {p q y : ℝ → ℝ}

private theorem Branch.satisfies (h : Branch I p q y) :
    Equation I (weight p) (fun x => deriv p x / 4) (oval p) (y / q)
      (residual p (y / q)) := by
  have hf (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (oval p) (4 * (deriv K (p x) * deriv p x)) x :=
    (((picard_fuchs (h.range x hx).2).1.hasDerivAt.comp x (h.dp x hx).hasDerivAt).const_mul 4)
  refine ⟨h.interval, ?_, ?_, (fun x hx => (hf x hx).differentiableAt), h.quotient, ?_, ?_⟩
  · intro x hx
    obtain ⟨hl, hr⟩ := h.range x hx
    exact div_ne_zero (mul_ne_zero hl.ne' (sub_ne_zero.mpr hr.ne')) (h.regular x hx)
  · intro x hx
    exact mul_ne_zero (by norm_num) (K_pos (h.range x hx).2).ne'
  · intro x hx
    -- Cancel p' in the flux *near* x before differentiating.
    have eqn : flux p (oval p) =ᶠ[nhds x]
        (fun t => 4 * (p t * (1 - p t) * deriv K (p t))) := by
      filter_upwards [h.domain.mem_nhds hx] with t ht
      unfold flux weight
      rw [(hf t ht).deriv]
      field_simp [h.regular t ht]
    obtain ⟨_, hd, hp⟩ := picard_fuchs (h.range x hx).2
    have a := (h.dp x hx).hasDerivAt
    have f' := (((a.mul ((hasDerivAt_const x (1 : ℝ)).sub a)).mul
      (hd.hasDerivAt.comp x a)).const_mul 4).congr_of_eventuallyEq eqn
    refine f'.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, oval]
    linear_combination (4 * deriv p x) * hp
  · intro x hx
    exact (h.slope x hx).hasDerivAt.congr_deriv (by unfold residual; ring)

def OnBranch : Prop :=
  ∀ (I : Set ℝ) (p q y : ℝ → ℝ) (c : ℝ), Branch I p q y →
    let S := intersections I p q y c
    let R := residual p (y / q)
    ((zeros I R).Finite → S.Finite ∧ S.ncard ≤ (zeros I R).ncard + 2) ∧
    ((∀ x ∈ I, R x = 0) → S = I ∨ S.Subsingleton)

theorem on_branch : OnBranch := by
  intro I p q y c h
  have eqn : intersections I p q y c = level I (oval p) (y / q) c := by
    ext x
    change (x ∈ I ∧ y x = c * oval p x * q x) ↔ (x ∈ I ∧ y x / q x = c * oval p x)
    by_cases hx : x ∈ I
    · rw [div_eq_iff (h.q_ne x hx)]
    · simp [hx]
  rw [eqn]
  exact ⟨counted _ _ _ _ _ _ _ h.satisfies, identity_case _ _ _ _ _ _ _ h.satisfies⟩

end

/-- info: 'LegendreComparison.on_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms on_branch

/-- info: 'LegendreComparison.counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms counted

/-- info: 'LegendreComparison.identity_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms identity_case

/-! ## A common polynomial for the residual on all regular branches -/

noncomputable section
open MvPolynomial PlaneBezout

/-- Use integer degree bounds. A negative bound means that the polynomial
vanishes. This convention handles low degrees, particularly lines. -/
private def Deg (P : Poly) (n : ℤ) : Prop := P = 0 ∨ (P.totalDegree : ℤ) ≤ n

namespace Deg
variable {P Q : Poly} {a b : ℤ}

private theorem up (h : Deg P a) (h' : a ≤ b) : Deg P b :=
  h.imp_right fun h => h.trans h'

private theorem add (h : Deg P a) (g : Deg Q a) : Deg (P+Q) a := by
  rcases h with rfl | h
  · simpa using g
  rcases g with rfl | g
  · exact Or.inr (by simpa using h)
  right
  have := totalDegree_add P Q
  omega

private theorem neg (h : Deg P a) : Deg (-P) a := by simpa [Deg] using h

private theorem sub (h : Deg P a) (g : Deg Q a) : Deg (P-Q) a := by
  simpa only [sub_eq_add_neg] using h.add g.neg

private theorem mul (h : Deg P a) (g : Deg Q b) : Deg (P*Q) (a+b) := by
  rcases h with rfl | h
  · exact Or.inl (zero_mul _)
  rcases g with rfl | g
  · exact Or.inl (mul_zero _)
  right
  have := totalDegree_mul P Q
  omega

private theorem pd (h : Deg P a) (i : Fin 2) : Deg (pderiv i P) (a-1) := by
  rcases h with rfl | h
  · exact Or.inl (map_zero _)
  by_cases h₀ : pderiv i P = 0
  · exact Or.inl h₀
  obtain ⟨s,hs,he⟩ := Finset.exists_mem_eq_sup (pderiv i P).support
    (by simpa using h₀) (fun s => s.sum (fun _ n => n))
  change (pderiv i P).totalDegree = _ at he
  rw [mem_support_iff, coeff_pderiv] at hs
  have hm : s + Finsupp.single i 1 ∈ P.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul hs)
  have hb := le_totalDegree hm
  have ha (s : Fin 2 →₀ ℕ) : s.sum (fun _ n => n) = s 0 + s 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  rw [ha] at he hb
  right
  fin_cases i <;> simp at hb <;> omega

end Deg

/-- A nonzero vertical derivative has strictly smaller total degree. -/
theorem degree_vertical {Q : Poly} (h : pderiv 1 Q ≠ 0) :
    (pderiv 1 Q).totalDegree < Q.totalDegree := by
  have hd := (Deg.pd (show Deg Q Q.totalDegree from Or.inr le_rfl) 1).resolve_left h
  omega

/-- Critical points of the abscissa include the singular points.
For a nonvertical factor the y-derivative is nonzero. -/
def Critical : Prop :=
  ∀ (Q : Poly) (m : ℕ), Q.totalDegree ≤ m → Irreducible Q → pderiv 1 Q ≠ 0 →
    (common Q (pderiv 1 Q)).Finite ∧ (common Q (pderiv 1 Q)).ncard ≤ m*(m-1)

theorem critical : Critical := by
  intro Q m hQ hirr h
  have hd := degree_vertical h
  have hn : ¬ Q ∣ pderiv 1 Q := by
    rintro ⟨a,ha⟩
    have h₀ : a ≠ 0 := by rintro rfl; simp [ha] at h
    rw [ha, totalDegree_mul_of_isDomain hirr.ne_zero h₀] at hd
    omega
  obtain ⟨hf,hc⟩ := factor_bound _ _ hirr hn
  exact ⟨hf, hc.trans (Nat.mul_le_mul hQ (by omega))⟩

/-- info: 'LegendreComparison.critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms critical

def tangent (Q f : Poly) := pderiv 1 Q * pderiv 0 f - pderiv 0 Q * pderiv 1 f

private theorem Deg.tan {Q F : Poly} {m n : ℤ} (hQ : Deg Q m) (hf : Deg F n) :
    Deg (tangent Q F) (n+m-2) :=
  (((hQ.pd 1).mul (hf.pd 0)).sub ((hQ.pd 0).mul (hf.pd 1))).up (by omega)

/-- On a graph with Q = 0, its flux has the rational form N / (T q²). -/
def N (Q p q : Poly) :=
  p * (1-p) * (-pderiv 0 Q * q - X 1 * tangent Q q)

def T (Q p : Poly) := pderiv 0 p * pderiv 1 Q

def numerator (Q p q : Poly) :=
  let D := tangent Q
  let n := N Q p q
  let t := T Q p
  D n * t * q - n * (D t * q + C 2 * t * D q) -
    C (1/4 : ℝ) * pderiv 0 p * X 1 * pderiv 1 Q * t * t * q * q

private theorem numerator_degree (Q p q : Poly) {d m : ℕ}
    (hP : p.totalDegree ≤ d) (hS : q.totalDegree ≤ d) (hF : Q.totalDegree ≤ m) :
    (numerator Q p q).totalDegree ≤ 5*d+3*m-5 := by
  have hp : Deg p d := Or.inr (by omega)
  have hq : Deg q d := Or.inr (by omega)
  have hQ : Deg Q m := Or.inr (by omega)
  have hC (x : ℝ) : Deg (C x) 0 := Or.inr (by simp)
  have h1 : Deg 1 (d : ℤ) := Or.inr (by simp)
  have hy : Deg (X 1) 1 := Or.inr (by simp)
  have ha : Deg (-pderiv 0 Q * q - X 1 * tangent Q q) ((d : ℤ)+m-1) :=
    (((hQ.pd 0).neg.mul hq).up (by omega)).sub ((hy.mul (hQ.tan hq)).up (by omega))
  have hn : Deg (N Q p q) (3*(d : ℤ)+m-1) := ((hp.mul (h1.sub hp)).mul ha).up (by omega)
  have ht : Deg (T Q p) ((d : ℤ)+m-2) := ((hp.pd 0).mul (hQ.pd 1)).up (by omega)
  have hb : Deg (tangent Q (T Q p) * q + C 2 * T Q p * tangent Q q)
      (2*(d : ℤ)+2*m-4) :=
    (((hQ.tan ht).mul hq).up (by omega)).add
      ((((hC 2).mul ht).mul (hQ.tan hq)).up (by omega))
  have hc := ((((hC (1/4)).mul (hp.pd 0)).mul hy).mul (hQ.pd 1))
  have he : Deg (numerator Q p q) (5*(d : ℤ)+3*m-5) :=
    (((((hQ.tan hn).mul ht).mul hq).up (by omega)).sub ((hn.mul hb).up (by omega))).sub
      (((((hc.mul ht).mul ht).mul hq).mul hq).up (by omega))
  rcases he with he | he
  · simp [he]
  omega

def xy (y : ℝ → ℝ) (x : ℝ) : Point := ![x, y x]

def value (y : ℝ → ℝ) (F : Poly) (x : ℝ) := eval (xy y x) F

variable {x : ℝ}

private theorem chain_rule (y : ℝ → ℝ) (F : Poly) (hy : DifferentiableAt ℝ y x) :
    HasDerivAt (value y F)
      (value y (pderiv 0 F) x + value y (pderiv 1 F) x * deriv y x) x := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    have he : value y (C a) = fun _ => a := by ext; simp [value]
    rw [he]
    simpa [value] using hasDerivAt_const x a
  | add f g hf hg =>
    have he : value y (f+g) = value y f + value y g := by ext; simp [value]
    rw [he]
    refine (hf.add hg).congr_deriv ?_
    simp only [value, map_add]
    ring
  | mul_X f i hf =>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have he : value y (f * X 0) = value y f * id := by ext; simp [value, xy]
      rw [he]
      refine (hf.mul (hasDerivAt_id x)).congr_deriv ?_
      simp [value, xy, pderiv_X]
      ring
    · have he : value y (f * X 1) = value y f * y := by ext; simp [value, xy]
      rw [he]
      refine (hf.mul hy.hasDerivAt).congr_deriv ?_
      simp [value, xy, pderiv_X]
      ring

/-- The polynomial Q vanishes on an open regular graph. The substitution
p is a polynomial in t alone. The proof also permits q to depend on y. -/
structure Regular (I : Set ℝ) (Q p q : Poly) (y : ℝ → ℝ) : Prop where
  domain : IsOpen I
  dy : ∀ x ∈ I, DifferentiableAt ℝ y x
  lies : ∀ x ∈ I, value y Q x = 0
  vertical : ∀ x ∈ I, value y (pderiv 1 Q) x ≠ 0
  p_horizontal : pderiv 1 p = 0
  p_ne : ∀ x ∈ I, value y (pderiv 0 p) x ≠ 0
  q_ne : ∀ x ∈ I, value y q x ≠ 0

namespace Regular

variable {Q p q : Poly} {y : ℝ → ℝ}

private theorem slope (h : Regular I Q p q y) (hx : x ∈ I) :
    deriv y x = -value y (pderiv 0 Q) x / value y (pderiv 1 Q) x := by
  have eqn : value y Q =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [h.domain.mem_nhds hx] with t ht
    exact h.lies t ht
  have H := (chain_rule y Q (h.dy x hx)).unique
    ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq eqn)
  apply (eq_div_iff (h.vertical x hx)).mpr
  linarith

private theorem along (h : Regular I Q p q y) (hx : x ∈ I) (F : Poly) :
    HasDerivAt (value y F) (value y (tangent Q F) x / value y (pderiv 1 Q) x) x := by
  refine (chain_rule y F (h.dy x hx)).congr_deriv ?_
  rw [h.slope hx]
  have hn := h.vertical x hx
  simp only [value, tangent, map_sub, map_mul] at hn ⊢
  field_simp
  ring

private theorem deriv_p (h : Regular I Q p q y) (hx : x ∈ I) :
    HasDerivAt (value y p) (value y (pderiv 0 p) x) x := by
  simpa [h.p_horizontal, value] using chain_rule y p (h.dy x hx)

private theorem T_ne (h : Regular I Q p q y) (hx : x ∈ I) : value y (T Q p) x ≠ 0 := by
  simp only [T, value, map_mul]
  exact mul_ne_zero (h.p_ne x hx) (h.vertical x hx)

private theorem flux_eq (h : Regular I Q p q y) (hx : x ∈ I) :
    flux (value y p) (y / value y q) x =
      value y (N Q p q) x / (value y (T Q p) x * value y q x * value y q x) := by
  have hp := h.p_ne x hx
  have hq := h.q_ne x hx
  have hv := h.vertical x hx
  unfold flux weight
  rw [((h.dy x hx).hasDerivAt.div (h.along hx q) hq).deriv, (h.deriv_p hx).deriv,
      h.slope hx]
  simp only [N, T, value, map_mul, map_neg, map_sub, map_one, eval_X] at hp hq hv ⊢
  rw [show xy y x 1 = y x from rfl]
  field_simp

private theorem diff_flux (h : Regular I Q p q y) (hx : x ∈ I) :
    HasDerivAt (flux (value y p) (y / value y q))
      (value y (numerator Q p q) x /
        (value y (pderiv 1 Q) x * (value y (T Q p) x)^2 * (value y q x)^3)
       + value y (pderiv 0 p) x / 4 * (y x / value y q x)) x := by
  have eqn : flux (value y p) (y / value y q) =ᶠ[nhds x]
      value y (N Q p q) / (value y (T Q p) * value y q * value y q) := by
    filter_upwards [h.domain.mem_nhds hx] with t ht
    exact h.flux_eq ht
  have hv := h.vertical x hx
  have ht := h.T_ne hx
  have hq := h.q_ne x hx
  have dq := h.along hx q
  have da := h.along hx (N Q p q)
  have db := ((h.along hx (T Q p)).mul dq).mul dq
  have H := (da.div db (mul_ne_zero (mul_ne_zero ht hq) hq)).congr_of_eventuallyEq eqn
  refine H.congr_deriv ?_
  simp only [Pi.mul_apply, numerator, value, map_mul, map_sub, map_add, eval_X,
    eval_C] at hv ht hq ⊢
  rw [show xy y x 1 = y x from rfl]
  field_simp
  ring

private theorem residual_eq (h : Regular I Q p q y) (hx : x ∈ I) :
    residual (value y p) (y / value y q) x =
      value y (numerator Q p q) x /
        (value y (pderiv 1 Q) x * (value y (T Q p) x)^2 * (value y q x)^3) := by
  rw [residual, (h.deriv_p hx).deriv, (h.diff_flux hx).deriv, Pi.div_apply, add_sub_cancel_right]

private theorem zero_iff (h : Regular I Q p q y) (hx : x ∈ I) :
    residual (value y p) (y / value y q) x = 0 ↔ value y (numerator Q p q) x = 0 := by
  rw [h.residual_eq hx, div_eq_zero_iff]
  simp [h.vertical x hx, h.T_ne hx, h.q_ne x hx]

private theorem branch (h : Regular I Q p q y) (hc : I.OrdConnected)
    (hr : ∀ x ∈ I, value y p x ∈ Ioo 0 1) : Branch I (value y p) (value y q) y := by
  refine ⟨hc, h.domain, hr, fun x hx => (h.deriv_p hx).differentiableAt, ?_, h.q_ne,
    fun x hx => (h.dy x hx).div (h.along hx q).differentiableAt (h.q_ne x hx),
    fun x hx => (h.diff_flux hx).differentiableAt⟩
  intro x hx
  rw [(h.deriv_p hx).deriv]
  exact h.p_ne x hx

end Regular

/-- The signed tangent numerator is independent of the branch. -/
def Certificate : Prop :=
  ∀ (Q p q : Poly) (d m : ℕ), p.totalDegree ≤ d → q.totalDegree ≤ d → Q.totalDegree ≤ m →
    (numerator Q p q).totalDegree ≤ 5*d+3*m-5 ∧
    ∀ (I : Set ℝ) (y : ℝ → ℝ), Regular I Q p q y → ∀ x ∈ I,
      residual (value y p) (y / value y q) x =
        value y (numerator Q p q) x /
          (value y (pderiv 1 Q) x * (value y (T Q p) x)^2 * (value y q x)^3)

theorem certificate : Certificate := by
  intro Q p q d m hp hq hQ
  exact ⟨numerator_degree Q p q hp hq hQ, fun _ _ h _ hx => h.residual_eq hx⟩

/-! ## Counting on disjoint pieces of one irreducible curve -/

/-- Map the disjoint union of the parameter sets into the finite point
set. Thus a bound for the points is paid only once across all pieces. -/
private theorem disjoint_count {k : ℕ} (Z : Fin k → Set ℝ) (y : Fin k → ℝ → ℝ)
    (C : Set Point) (hC : C.Finite)
    (hz : ∀ i x, x ∈ Z i → xy (y i) x ∈ C)
    (hd : ∀ i j x x', x ∈ Z i → x' ∈ Z j → xy (y i) x = xy (y j) x' → i = j) :
    (∀ i, (Z i).Finite) ∧ ∑ i, (Z i).ncard ≤ C.ncard := by
  classical
  let f : (Σ i, Z i) → C := fun z => ⟨xy (y z.1) z.2, hz z.1 _ z.2.property⟩
  have hi : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,x'⟩ he
    have hp : xy (y i) x = xy (y j) x' := congrArg Subtype.val he
    have hij := hd i j x x' x.property x'.property hp
    subst j
    have hx : x = x' := Subtype.ext (congrFun hp 0)
    rw [hx]
  let _ : Fintype C := hC.fintype
  let _ (i : Fin k) : Fintype (Z i) := Fintype.ofInjective (fun x => f ⟨i,x⟩)
    (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (hi h)).2)
  refine ⟨fun i => Set.toFinite _, ?_⟩
  simpa only [Fintype.card_sigma, fintypeCard_eq_ncard] using Fintype.card_le_of_injective f hi

/-- The degree bounds and polynomial data are common to all pieces.
Disjointness is in the plane. The parameter intervals may overlap. -/
def Pieces : Prop :=
  ∀ (Q p q : Poly) (d m k : ℕ), p.totalDegree ≤ d → q.totalDegree ≤ d →
    Q.totalDegree ≤ m → Irreducible Q →
    ∀ (I : Fin k → Set ℝ) (y : Fin k → ℝ → ℝ) (c : Fin k → ℝ),
    (∀ i, Regular (I i) Q p q (y i)) →
    (∀ i, (I i).OrdConnected) → (∀ i x, x ∈ I i → value (y i) p x ∈ Ioo 0 1) →
    (∀ i j x x', x ∈ I i → x' ∈ I j → xy (y i) x = xy (y j) x' → i = j) →
    let S := fun i => intersections (I i) (value (y i) p) (value (y i) q) (y i) (c i)
    let Z := fun i => zeros (I i) (residual (value (y i) p) (y i / value (y i) q))
    (Q ∣ numerator Q p q → ∀ i, S i = I i ∨ (S i).Subsingleton) ∧
    (¬ Q ∣ numerator Q p q → (∀ i, (Z i).Finite ∧ (S i).Finite) ∧
      ∑ i, (Z i).ncard ≤ m*(5*d+3*m-5) ∧ ∑ i, (S i).ncard ≤ m*(5*d+3*m-5) + 2*k)

theorem pieces : Pieces := by
  intro Q p q d m k hp hq hQ hirr I y c h hI hr hd S Z
  have cmp (i : Fin k) := on_branch _ _ _ _ (c i) ((h i).branch (hI i) (hr i))
  constructor
  · rintro ⟨a,ha⟩ i
    apply (cmp i).2
    intro x hx
    apply ((h i).zero_iff hx).mpr
    have hpz := (h i).lies x hx
    change eval _ Q = 0 at hpz
    rw [ha, value, map_mul, hpz, zero_mul]
  intro hn
  obtain ⟨hc,hb⟩ := factor_bound Q (numerator Q p q) hirr hn
  obtain ⟨hf,hz⟩ := disjoint_count Z y _ hc
    (fun i x hx => ⟨(h i).lies x hx.1, ((h i).zero_iff hx.1).mp hx.2⟩)
    (fun i j x x' hx hx' => hd i j x x' hx.1 hx'.1)
  have hm := hz.trans (hb.trans (Nat.mul_le_mul hQ (numerator_degree Q p q hp hq hQ)))
  have hs (i) : (S i).Finite ∧ (S i).ncard ≤ (Z i).ncard + 2 := (cmp i).1 (hf i)
  refine ⟨fun i => ⟨hf i, (hs i).1⟩, hm, ?_⟩
  calc
    _ ≤ ∑ i, ((Z i).ncard + 2) := Finset.sum_le_sum fun i _ => (hs i).2
    _ = (∑ i, (Z i).ncard) + 2*k := by simp [Finset.sum_add_distrib, mul_comm]
    _ ≤ _ := Nat.add_le_add_right hm _

end

/-- info: 'LegendreComparison.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certificate

/-- info: 'LegendreComparison.pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pieces

end LegendreComparison
