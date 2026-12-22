import KneserGraphHeight
import KneserJets
import Mathlib.Order.Filter.Germ.Basic

/-!
# A finite height test for rational rates

Coefficients converge and the original indeterminates grow at most
polynomially at the chosen scale. Adjoin bounded rational functions
whose denominators have polynomially bounded inverses. Their graph
equations increase height. Use the bounded reciprocal scales in the
smaller polynomial ring to count the remaining possible height.
-/

set_option autoImplicit false

noncomputable section
namespace KneserRates

open Filter MvPolynomial KneserJets
open scoped Topology

abbrev Tail := Germ (atTop : Filter ℕ) ℝ

/-- The choice of representative affects only finitely many terms. -/
def rep (g : Tail) : Seq := Quotient.out g

@[simp] theorem rep_spec (g : Tail) : (rep g : Tail) = g := Quotient.out_eq' g

theorem rep_eq {g : Tail} {x : Seq} (h : (x : Tail) = g) : x =ᶠ[atTop] rep g :=
  Germ.coe_eq.mp (h.trans (rep_spec g).symm)

theorem poly_congr {u x y : Seq} (hp : Poly u x) (h : x =ᶠ[atTop] y) : Poly u y :=
  hp.congr (h.mono fun _ e => congrArg abs e)

theorem poly_limit {u x : Seq} {a : ℝ} (hu : Tendsto u atTop atTop) (h : Tendsto x atTop (𝓝 a)) :
    Poly u x := by
  obtain ⟨b, hb⟩ := h.abs.isBoundedUnder_le.eventually_le
  refine ⟨1, ?_⟩
  filter_upwards [hb, hu.eventually_ge_atTop b] with n hn hu
  simpa using hn.trans hu

theorem poly_pow {u x : Seq} (hx : Poly u x) (d : ℕ) : Poly u (x^d) := by
  induction d with
  | zero => exact ⟨0, by simp⟩
  | succ d ih => rw [pow_succ]; exact ih.times hx

theorem poly_le {u v x : Seq} (h : ∀ᶠ n in atTop, 0 ≤ u n ∧ u n ≤ v n) (hx : Poly u x) :
    Poly v x := by
  obtain ⟨d,hd⟩ := hx
  refine ⟨d, ?_⟩
  filter_upwards [h, hd] with n hn hd
  exact hd.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn.1 hn.2 d) (abs_nonneg _))

def Negligible (u x : Seq) : Prop :=
  ∀ k : ℕ, Tendsto (fun n => x n * u n ^ k) atTop (𝓝 0)

theorem Negligible.congr {u x y : Seq} (hx : Negligible u x) (h : x =ᶠ[atTop] y) :
    Negligible u y := fun k => (hx k).congr' (h.mono fun n e => congrArg (· * u n ^ k) e)

theorem Negligible.times {u x y : Seq} (hx : Negligible u x) (hy : Poly u y)
    (hu : Tendsto u atTop atTop) : Negligible u (y*x) := by
  obtain ⟨d,hd⟩ := hy
  intro k
  apply squeeze_zero_norm' _ (tendsto_zero_iff_norm_tendsto_zero.mp (hx (d+k)))
  filter_upwards [hu.eventually_ge_atTop 0, hd] with n hn hb
  simp only [Pi.one_apply, abs_one, mul_one] at hb
  simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_pow, abs_of_nonneg hn, pow_add]
  calc
    _ ≤ u n ^ d * |x n| * u n ^ k := by gcongr
    _ = _ := by ring

variable {R ι : Type*} [CommRing R] {u : Seq}

def Grows (u : Seq) (f : R →+* Tail) := ∀ a, Poly u (rep (f a))

def Converges (f : R →+* Tail) := ∀ a, ∃ c : ℝ, Tendsto (rep (f a)) atTop (𝓝 c)

def extend (f : R →+* Tail) (x : ι → Seq) : MvPolynomial ι R →+* Tail :=
  eval₂Hom f (fun i => (x i : Tail))

@[simp] theorem extend_C (f : R →+* Tail) (x : ι → Seq) (a : R) :
    extend f x (C a) = f a := by simp [extend]

@[simp] theorem extend_X (f : R →+* Tail) (x : ι → Seq) (i : ι) :
    extend f x (X i) = (x i : Tail) := by simp [extend]

theorem Grows.extend {f : R →+* Tail} (hf : Grows u f) (hu : Tendsto u atTop atTop)
    {x : ι → Seq} (hx : ∀ i, Poly u (x i)) : Grows u (extend f x) := by
  intro a
  induction a using MvPolynomial.induction_on with
  | C a => rw [extend_C]; exact hf a
  | add a b ha hb => exact poly_congr (ha.plus hb hu) (rep_eq (by simp))
  | mul_X a i ha => exact poly_congr (ha.times (hx i)) (rep_eq (by simp))

theorem Converges.extend {f : R →+* Tail} (hf : Converges f) {x : ι → Seq}
    (hx : ∀ i, ∃ c : ℝ, Tendsto (x i) atTop (𝓝 c)) : Converges (extend f x) := by
  intro a
  induction a using MvPolynomial.induction_on with
  | C a => rw [extend_C]; exact hf a
  | add a b ha hb =>
    obtain ⟨c,hc⟩ := ha
    obtain ⟨d,hd⟩ := hb
    refine ⟨c+d, (hc.add hd).congr' ?_⟩
    exact rep_eq (x := rep (_root_.KneserRates.extend f x a) + rep (_root_.KneserRates.extend f x b)) (by simp)
  | mul_X a i ha =>
    obtain ⟨c,hc⟩ := ha
    obtain ⟨d,hd⟩ := hx i
    refine ⟨c*d, (hc.mul hd).congr' ?_⟩
    exact rep_eq (x := rep (_root_.KneserRates.extend f x a) * x i) (by simp)

theorem Converges.grows {f : R →+* Tail} (hf : Converges f) (hu : Tendsto u atTop atTop) :
    Grows u f := fun a => poly_limit hu (hf a).choose_spec

/-- The ideal of all relations negligible at u. -/
def ideal (u : Seq) (f : R →+* Tail) (hu : Tendsto u atTop atTop) (hf : Grows u f) : Ideal R where
  carrier := {a | Negligible u (rep (f a))}
  zero_mem' := by
    apply Negligible.congr (x := 0) _ (rep_eq (by simp))
    intro k; simp
  add_mem' := by
    intro a b ha hb
    apply Negligible.congr (x := rep (f a) + rep (f b)) _ (rep_eq (by simp))
    intro k
    simpa [add_mul] using (ha k).add (hb k)
  smul_mem' := by
    intro a b hb
    exact (Negligible.times hb (hf a) hu).congr (rep_eq (by simp))

def boundedEval (f : R →+* Tail) (hf : Converges f) : KneserScope.BoundedEval R where
  val a := rep (f a)
  zero := (rep_eq (x := 0) (by simp)).symm
  one := (rep_eq (x := 1) (by simp)).symm
  add a b := (rep_eq (x := rep (f a) + rep (f b)) (by simp)).symm
  mul a b := (rep_eq (x := rep (f a) * rep (f b)) (by simp)).symm
  bounded a := (hf a).choose_spec.norm.isBoundedUnder_le

/-- Rational along the sequence with polynomial cost of inversion at scale u.
The denominator and numerator are elements of the actual stage ring. -/
def RationalAt (u : Seq) (f : R →+* Tail) (y : Seq) : Prop :=
  ∃ a b : R, ∃ w : Seq, Poly u w ∧ f a * (w : Tail) = 1 ∧ f a * (y : Tail) = f b

namespace RationalAt

variable {f : R →+* Tail} {x y : Seq}

theorem value (a : R) (he : f a = (x : Tail)) : RationalAt u f x :=
  ⟨1, a, 1, ⟨0, by simp⟩, by simp, by simp [he]⟩

theorem add (hx : RationalAt u f x) (hy : RationalAt u f y) : RationalAt u f (x+y) := by
  obtain ⟨a,b,w,hw,ha,hb⟩ := hx
  obtain ⟨c,d,v,hv,hc,hd⟩ := hy
  refine ⟨a*c, b*c + a*d, w*v, hw.times hv, ?_, ?_⟩
  · rw [map_mul, Germ.coe_mul, mul_mul_mul_comm, ha, hc, one_mul]
  · rw [map_mul, Germ.coe_add, map_add, map_mul, map_mul, ← hb, ← hd]
    ring

theorem mul (hx : RationalAt u f x) (hy : RationalAt u f y) : RationalAt u f (x*y) := by
  obtain ⟨a,b,w,hw,ha,hb⟩ := hx
  obtain ⟨c,d,v,hv,hc,hd⟩ := hy
  refine ⟨a*c, b*d, w*v, hw.times hv, ?_, ?_⟩
  · rw [map_mul, Germ.coe_mul, mul_mul_mul_comm, ha, hc, one_mul]
  · rw [map_mul, map_mul, Germ.coe_mul, mul_mul_mul_comm, hb, hd]

theorem inv (hx : RationalAt u f x) (hd : Divisor u x) : RationalAt u f x⁻¹ := by
  obtain ⟨a,b,w,hw,ha,hb⟩ := hx
  have he : (x : Tail) * (↑(x⁻¹) : Tail) = 1 := by
    rw [← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
    exact hd.1.mono fun n hn => mul_inv_cancel₀ hn
  refine ⟨b, a, w*x⁻¹, hw.times hd.2, ?_, ?_⟩
  · rw [← hb, Germ.coe_mul, mul_mul_mul_comm, ha, he, one_mul]
  · rw [← hb, mul_assoc, he, mul_one]

theorem congr (hx : RationalAt u f x) (he : x =ᶠ[atTop] y) : RationalAt u f y := by
  obtain ⟨a,b,w,hw,ha,hb⟩ := hx
  exact ⟨a,b,w,hw,ha,he.germ_eq ▸ hb⟩

end RationalAt

theorem ideal_graph {f : R →+* Tail} (hu : Tendsto u atTop atTop) (hf : Grows u f)
    [IsNoetherianRing R] {h : ℕ} {x : Fin h → Seq} (hx : ∀ i, Poly u (x i))
    (hr : ∀ i, RationalAt u f (x i)) :
    (ideal u f hu hf).height + (h : ℕ∞) ≤ (ideal u (extend f x) hu (hf.extend hu hx)).height := by
  let F := extend f x
  apply graph_lower
  · intro a ha
    change Negligible u (rep (extend f x (C a)))
    rw [extend_C]; exact ha
  intro i
  obtain ⟨a,b,w,hw,ha,hb⟩ := hr i
  refine ⟨a,b,?_,?_⟩
  · change Negligible u (rep (F (C a * X i - C b)))
    apply Negligible.congr (x := 0) _ (rep_eq (by simp [F, hb]))
    intro k; simp
  · intro y hy
    change Negligible u (rep (F (C a * y))) at hy
    change Negligible u (rep (F y))
    apply (hy.times hw hu).congr
    apply rep_eq
    rw [Germ.coe_mul, rep_spec, map_mul, show F (C a) = f a from extend_C _ _ _,
      ← mul_assoc, mul_comm _ (f a), ha, one_mul]

/-- The rational rates need not generate the stage ring or its fraction field. -/
theorem rational_height [IsNoetherianRing R] [Finite ι] {p h : ℕ}
    (hdim : ringKrullDim R ≤ (p : ℕ)) (f : R →+* Tail) (hf : Converges f)
    (y : ι → Seq) (hu : Tendsto u atTop atTop) (hy : ∀ i, Poly u (y i))
    (Z : Fin (h+1) → Seq)
    (hz : ∀ i, Tendsto (Z i) atTop atTop)
    (hpoly : Poly u (Z 0)) (hg : ∀ i j, i < j → Gap (Z j) (Z i))
    (hr : ∀ i, RationalAt u (extend f y) (Z i)⁻¹) :
    (ideal u (extend f y) hu ((hf.grows hu).extend hu hy)).height + (↑(h+1) : ℕ∞)
      ≤ (↑(p + Nat.card ι) : ℕ∞) := by
  let x (i) := (Z i)⁻¹
  have hx (i) : Tendsto (x i) atTop (𝓝 0) := (hz i).inv_tendsto_atTop
  have hp (i) := poly_limit hu (hx i)
  let D := MvPolynomial (Fin (h+1)) R
  let F := extend f x
  let E := boundedEval F (hf.extend fun i => ⟨0,hx i⟩)
  let idx (k : ℕ) : Fin (h+1) := ⟨min k h, by omega⟩
  have reci (j : ℕ) (_ : j ≤ h) :
      ∀ᶠ n in atTop, E.val (X (idx j)) n * Z (idx j) n = 1 := by
    have he : x (idx j) =ᶠ[atTop] E.val (X (idx j)) := rep_eq (by simp [F])
    filter_upwards [he, (hz (idx j)).eventually_gt_atTop 0] with n he hn
    rw [← he]
    exact inv_mul_cancel₀ hn.ne'
  have hgap (j : ℕ) (hj : j < h) : Gap (Z (idx (j+1))) (Z (idx j)) :=
    hg _ _ (by change min j h < min (j+1) h; omega)
  obtain ⟨hcount,hprop⟩ := E.scales_height h (fun j => Z (idx j)) (fun j => X (idx j))
    reci hgap (hx _)
  have hd : ringKrullDim D ≤ (↑((p : ℕ∞) + ↑(h+1)) : WithBot ℕ∞) := by
    rw [show ringKrullDim D = _ from MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      Nat.card_fin, WithBot.coe_add, WithBot.coe_natCast, WithBot.coe_natCast]
    exact add_le_add_left hdim _
  have he : E.vanishing.height ≤ (p : ℕ∞) + ↑(h+1) :=
    WithBot.coe_le_coe.mp ((Ideal.height_le_ringKrullDim_of_ne_top hprop).trans hd)
  have h0 : idx 0 = 0 := by ext; simp [idx]
  rw [h0] at hcount
  have hsmall : (E.negligible (Z 0)).height ≤ (p : ℕ∞) :=
    (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp (hcount.trans he)
  let Y := extend f y
  let G := extend Y x
  have hy' := (hf.grows hu).extend hu hy
  let K := ideal u G hu (hy'.extend hu hp)
  have hcomp : G.comp (MvPolynomial.map C) = F := by
    apply ringHom_ext
    · intro a; simp [G,F,Y]
    · intro i; simp [G,F]
  have hle : K.comap (MvPolynomial.map C) ≤ E.negligible (Z 0) := by
    intro a ha k
    change Negligible u (rep ((G.comp (MvPolynomial.map C)) a)) at ha
    rw [hcomp] at ha
    change Tendsto (fun n => rep (F a) n * Z 0 n ^ k) atTop (𝓝 0)
    simpa [mul_comm] using (ha.times (poly_pow hpoly k) hu 0)
  rw [Nat.cast_add]
  exact (ideal_graph hu hy' hp hr).trans ((graph_upper K).trans
    (add_le_add ((Ideal.height_mono hle).trans hsmall) le_rfl))

end KneserRates
