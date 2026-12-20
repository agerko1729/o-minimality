module

public import PeriodPureRotation.Average
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section

/-! # An integral Riemann form for an upper-half-plane spectrum -/

noncomputable section

open Set Function
open scoped Classical ComplexOrder
namespace SharpPeriods.PureRotation
open RationalHodge FiniteHodge PureDegeneration Hodge.Decomposition
variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (h : Hodge.Full L)

variable (T : Module.End ℂ V) (B : Bil V) (m : ℕ)

abbrev Root := {z : ℂ // z^m=1 ∧ 0<z.im}

def upper : Submodule ℂ V := ⨆ z : Root m,T.eigenspace z.val

theorem includes (z : Root m) {x} (a : T x = z.val • x) : x ∈ upper T m :=
  le_iSup (fun z : Root m => T.eigenspace z.val) z (Module.End.mem_eigenspace_iff.mpr a)

theorem decompose (x) (a : x∈upper T m) : ∃ s : Finset (Root m),∃ w : Root m → V,
    (∀z,T (w z) = z.val • w z) ∧ x = ∑ z∈s,w z := by
  obtain ⟨v,b,c⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp a
  exact ⟨v.support,v,fun z => Module.End.mem_eigenspace_iff.mp (b z),c.symm⟩

variable {m} (n : 0<m) {z u : ℂ} {x y : V}

include n in
theorem norm (e : z^m=1) : z*star z = 1 := by
  rw [Complex.star_def,Complex.mul_conj,←Complex.sq_norm,Complex.norm_eq_one_of_pow_eq_one e n.ne',
    one_pow,Complex.ofReal_one]

include n in
theorem unequal (e : z^m=1) (a : u ≠ star z) : z*u ≠ 1 := by
  have eq := norm n e
  have b : z ≠ 0 := by intro t;rw [t,zero_mul] at eq;exact zero_ne_one eq
  exact fun t => a (mul_left_cancel₀ b (t.trans eq.symm))

theorem rotate (a : 0<z.im) : 0 < Complex.I * (star z - z) := by
  apply Complex.pos_iff.mpr
  simp [Complex.mul_re,Complex.mul_im]
  exact a

theorem period (a : T x = z • x) (e : z^m=1) : (T^m) x = x := by
  by_cases b : x=0
  · rw [b,map_zero]
  have g : T.HasEigenvector z x := ⟨Module.End.mem_eigenspace_iff.mpr a,b⟩
  rw [g.pow_apply,e,one_smul]

theorem other (t : MapsTo T L L) (a : T x = z • x) : T (cc h x) = star z • cc h x := by
  rw [commute h T t,a,LinearMap.map_smulₛₗ];rfl

theorem skew_value (a : T x = z • x) (b : T y = u • y) :
    skew T B x y = (u-z) * B x y := by
  rw [skew_eq,a,b,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,sub_mul]

include n in
theorem orthogonal (a : T x = z • x) (b : T y = u • y) (e : z^m=1) (f : u^m=1) (g : u ≠ star z) :
    skew T (total T B m) x y = 0 := by
  have eq := invariant T B m x y (period T a e) (period T b f)
  let Q := total T B m
  change Q (T x) (T y) = Q x y at eq
  rw [a,b,map_smul Q,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,←mul_assoc] at eq
  have v : Q x y=0 := by
    by_contra t
    exact unequal n e g (mul_right_cancel₀ t (eq.trans (one_mul _).symm))
  rw [skew_value T _ a b,v,mul_zero]

end SharpPeriods.PureRotation
end

noncomputable section

open Set Function
open scoped Classical ComplexOrder
namespace SharpPeriods.PureRotation
open RationalHodge FiniteHodge PureDegeneration Hodge.Decomposition
variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (h : Hodge.Full L)

variable (T : Module.End ℂ V) (B : Bil V) (m : ℕ)
variable (n : 0<m)

include n in
theorem isotropic {x y} (a : x∈upper T m) (b : y∈upper T m) : skew T (total T B m) x y = 0 := by
  obtain ⟨s,w,hw,rfl⟩ := decompose T m x a
  obtain ⟨t,v,hv,rfl⟩ := decompose T m y b
  rw [map_sum (skew T (total T B m)),LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun u _ => orthogonal T B n (hw z) (hv u) z.prop.1 u.prop.1 ?_
  intro e
  have g := u.prop.2
  rw [e,Complex.star_def,Complex.conj_im] at g
  exact (not_lt.mpr (neg_nonpos.mpr z.prop.2.le)) g

variable (t : MapsTo T L L) (b : Positive h B)
include n t b

theorem on_ray (z : Root m) (x : V) (hx : T x = z.val • x) (e : x≠0) :
    0 < Complex.I * skew T (total T B m) x (cc h x) := by
  rw [skew_value T _ hx (other h T t hx),←mul_assoc]
  exact mul_pos (rotate z.prop.2) ((positive h T B m b t n).positive _ e)

theorem on_upper (x : V) (a : x∈upper T m) (e : x≠0) :
    0 < Complex.I * skew T (total T B m) x (cc h x) := by
  let Q := skew T (total T B m)
  obtain ⟨s,w,hw,eq⟩ := decompose T m x a
  have nz : ∃z∈s,w z ≠ 0 := by
    by_contra! h
    exact e (eq.trans (Finset.sum_eq_zero h))
  have f (z : Root m) (hz : z∈s) : Q (w z) (cc h x) = Q (w z) (cc h (w z)) := by
    rw [eq,map_sum,map_sum]
    refine Finset.sum_eq_single z (fun u _ a => ?_) (fun v => (v hz).elim)
    have r : star u.val ^ m = 1 := by rw [←star_pow,u.prop.1,star_one]
    exact orthogonal T B n (hw z) (other h T t (hw u)) z.prop.1 r
      (fun c => a (Subtype.ext (star_injective c)))
  change 0 < Complex.I * Q x (cc h x)
  nth_rw 1 [eq]
  rw [map_sum,LinearMap.sum_apply,Finset.mul_sum]
  refine Finset.sum_pos' (fun z hz => ?_) ?_
  · rw [f z hz]
    by_cases h0 : w z=0
    · rw [h0,map_zero,LinearMap.zero_apply,mul_zero]
    exact (on_ray h T B m n t b z _ (hw z) h0).le
  obtain ⟨z,hz,he⟩ := nz
  refine ⟨z,hz,?_⟩
  rw [f z hz]
  exact on_ray h T B m n t b z _ (hw z) he

theorem polarization (U : Submodule ℂ V) (d : Module.finrank ℂ V = 2 * Module.finrank ℂ U)
    (s : U ≤ upper T m) : Riemann h U (skew T (total T B m)) := by
  have q := positive h T B m b t n
  exact ⟨d,integral h T _ q t,antisym h T _ q,real h T _ q t,
    fun _ a _ e => isotropic T B m n (s a) (s e),fun x a => on_upper h T B m n t b x (s a)⟩

end SharpPeriods.PureRotation
