import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Distinct real intersections of two affine plane curves

Interpolate the values on any finite subset of common zeros in
sufficiently large total degree. The kernel contains all differences
Pa−Qb of that degree. Relative primality describes the kernel of the
difference map itself. Two applications of rank-nullity leave the
product of the two degrees as a bound, independent of the subset.

This proves the affine point count used in Theorem 2.4. It does not
count intersection multiplicities or decompose the curve into arcs.
-/

noncomputable section
open Set MvPolynomial
namespace PlaneBezout

abbrev Point := Fin 2 → ℝ
abbrev Poly := MvPolynomial (Fin 2) ℝ
private abbrev V (D : ℕ) := restrictTotalDegree (Fin 2) ℝ D

/-! ## Counting the monomials of bounded total degree -/

private abbrev Mon (d : ℕ) := {a : Fin 2 →₀ ℕ // a.sum (fun _ b => b) ≤ d}
private abbrev Index (d : ℕ) := Σ i : Fin (d+1), Fin (i.val+1)

private theorem sum_two (a : Fin 2 →₀ ℕ) :
    a.sum (fun _ b => b) = a 0 + a 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private def exponents {d : ℕ} (ij : Index d) : Mon d := by
  let e : (Fin 2 →₀ ℕ) ≃ (Fin 2 → ℕ) := Finsupp.equivFunOnFinite
  let a := e.symm ![ij.1.val - ij.2.val, ij.2.val]
  refine ⟨a, ?_⟩
  rw [sum_two]
  change (ij.1.val - ij.2.val) + ij.2.val ≤ d
  have := ij.1.isLt
  have := ij.2.isLt
  omega

private theorem bij (d : ℕ) : Function.Bijective (exponents (d := d)) := by
  constructor
  · rintro ⟨i,j⟩ ⟨i',j'⟩ he
    have h₀ := congrArg (fun a : Mon d => a.val 0) he
    have h₁ := congrArg (fun a : Mon d => a.val 1) he
    change i.val - j.val = i'.val - j'.val at h₀
    change j.val = j'.val at h₁
    have hi : i = i' := Fin.ext (by have := j.isLt; have := j'.isLt; omega)
    subst i'
    have hj := Fin.ext h₁
    subst j'
    rfl
  rintro ⟨a,ha⟩
  rw [sum_two] at ha
  let i : Fin (d+1) := ⟨a 0 + a 1, by omega⟩
  let j : Fin (i.val+1) := ⟨a 1, by change a 1 < a 0 + a 1 + 1; omega⟩
  refine ⟨⟨i,j⟩, Subtype.ext (Finsupp.ext fun z => ?_)⟩
  fin_cases z
  · change a 0 + a 1 - a 1 = a 0
    omega
  rfl

private theorem triangular (d : ℕ) :
    2 * (∑ i : Fin (d+1), (i.val+1)) = (d+1)*(d+2) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

private theorem dim (d : ℕ) :
    2 * Module.finrank ℝ (V d) = (d+1)*(d+2) := by
  let b : Module.Basis (Mon d) ℝ (V d) := basisRestrictSupport ℝ _
  let e := Equiv.ofBijective exponents (bij d)
  rw [Module.finrank_eq_card_basis (b.reindex e.symm), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact triangular d

/-! ## Interpolating arbitrary data on a finite set -/

private theorem separator {x y : Point} (h : x ≠ y) :
    ∃ f : Poly, eval x f = 1 ∧ eval y f = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  refine ⟨C (x i - y i)⁻¹ * (X i - C (y i)), ?_, ?_⟩
  · simp [sub_ne_zero.mpr hi]
  simp

private theorem selector (s : Finset Point) (x : s) :
    ∃ f : Poly, ∀ y : s, eval y.val f = if x = y then 1 else 0 := by
  classical
  have sep (y : s) :
      ∃ f : Poly, eval x.val f = 1 ∧ (x ≠ y → eval y.val f = 0) := by
    by_cases h : x = y
    · exact ⟨1, map_one _, fun hn => (hn h).elim⟩
    obtain ⟨f, hx, hy⟩ := separator (fun hxy => h (Subtype.ext hxy))
    exact ⟨f, hx, fun _ => hy⟩
  choose f hx hy using sep
  refine ⟨∏ y, f y, fun y => ?_⟩
  rw [map_prod]
  split_ifs with h
  · subst y
    simp only [hx, Finset.prod_const_one]
  exact Finset.prod_eq_zero (Finset.mem_univ y) (hy y h)

private def evaluation (s : Finset Point) (d : ℕ) : V d →ₗ[ℝ] (s → ℝ) :=
  LinearMap.pi fun x => (aeval x.val).toLinearMap.comp (V d).subtype

private theorem evaluation_apply (s : Finset Point) (d : ℕ) (f : V d) (x : s) :
    evaluation s d f x = eval x.val f.val := by
  exact congrFun (aeval_eq_eval x.val) f.val

private theorem interpolation (s : Finset Point) (d₀ : ℕ) :
    ∃ d, Function.Surjective (evaluation s (d₀+d)) := by
  classical
  choose f hf using selector s
  let d := ∑ x, (f x).totalDegree
  let F : s → V (d₀+d) := fun x => ⟨f x, (mem_restrictTotalDegree _ _ _).mpr
    ((Finset.single_le_sum (f := fun y => (f y).totalDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans (Nat.le_add_left _ _))⟩
  refine ⟨d, fun v => ⟨∑ x, v x • F x, ?_⟩⟩
  ext y
  simp [map_sum, evaluation_apply, F, hf, mul_ite]

/-! ## Multiples in the kernel of evaluation -/

def common (P Q : Poly) : Set Point := {x | eval x P = 0 ∧ eval x Q = 0}

private def mult (P : Poly) (d t : ℕ) (h : P.totalDegree + d ≤ t) :
    V d →ₗ[ℝ] V t :=
  LinearMap.codRestrict (V t) ((LinearMap.mulLeft ℝ P).comp (V d).subtype) (fun f =>
    (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul P f.val).trans
      ((Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).mp f.property) _).trans h)))

private abbrev Pair (P Q : Poly) (d : ℕ) := V (Q.totalDegree+d) × V (P.totalDegree+d)
private abbrev deg (P Q : Poly) (d : ℕ) := P.totalDegree + Q.totalDegree + d

/-- The pair (a,b) represents Pa−Qb, which vanishes at every common zero. -/
private def difference (P Q : Poly) (d : ℕ) : Pair P Q d →ₗ[ℝ] V (deg P Q d) :=
  (mult P _ _ (by unfold deg; omega)).comp (LinearMap.fst ℝ _ _) -
  (mult Q _ _ (by unfold deg; omega)).comp (LinearMap.snd ℝ _ _)

private def relation (P Q : Poly) (d : ℕ) : V d →ₗ[ℝ] Pair P Q d :=
  (mult Q d _ le_rfl).prod (mult P d _ le_rfl)

private theorem range_le (P Q : Poly) (d : ℕ) (s : Finset Point) (h : ↑s ⊆ common P Q) :
    (difference P Q d).range ≤ (evaluation s (deg P Q d)).ker := by
  rintro _ ⟨⟨a,b⟩,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext x
  rw [evaluation_apply]
  change eval x.val (P*a.val - Q*b.val) = 0
  obtain ⟨hP,hQ⟩ := h x.property
  rw [map_sub, map_mul, map_mul, hP, hQ, zero_mul, zero_mul, sub_self]

/-- Relative primality forces every relation to be (Qc,Pc).
Exact degree addition bounds the degree of the multiplier c. -/
private theorem ker_le {P Q : Poly} (hP : P ≠ 0) (h : IsRelPrime P Q) (d : ℕ) :
    (difference P Q d).ker ≤ (relation P Q d).range := by
  rintro ⟨a,b⟩ hab
  have he := congrArg Subtype.val (LinearMap.mem_ker.mp hab)
  change P*a.val - Q*b.val = 0 at he
  have he' := sub_eq_zero.mp he
  obtain ⟨c,hc⟩ := h.dvd_of_dvd_mul_left (show P ∣ Q*b.val from ⟨a.val,he'.symm⟩)
  have ha : a.val = Q*c := by
    apply mul_left_cancel₀ hP
    rw [he', hc, mul_left_comm]
  have hd : c ∈ V d := by
    by_cases h₀ : c = 0
    · rw [h₀]
      exact (V d).zero_mem
    have hb := (mem_restrictTotalDegree _ _ _).mp b.property
    rw [hc, totalDegree_mul_of_isDomain hP h₀] at hb
    exact (mem_restrictTotalDegree _ _ _).mpr (Nat.le_of_add_le_add_left hb)
  exact ⟨⟨c,hd⟩, Prod.ext (Subtype.ext ha.symm) (Subtype.ext hc.symm)⟩

/-! ## Rank-nullity and the bound on all common zeros -/

private theorem dim_identity (m n d : ℕ) :
    Module.finrank ℝ (V (m+n+d)) + Module.finrank ℝ (V d) =
      m*n + Module.finrank ℝ (V (n+d)) + Module.finrank ℝ (V (m+d)) := by
  have h : 2 * (Module.finrank ℝ (V (m+n+d)) + Module.finrank ℝ (V d)) =
      2 * (m*n + Module.finrank ℝ (V (n+d)) + Module.finrank ℝ (V (m+d))) := by
    simp only [mul_add, dim]
    ring
  omega

private theorem finite_bound {P Q : Poly} (hP : P ≠ 0) (h : IsRelPrime P Q)
    (s : Finset Point) (hs : ↑s ⊆ common P Q) :
    s.card ≤ P.totalDegree * Q.totalDegree := by
  obtain ⟨d,hd⟩ := interpolation s (P.totalDegree + Q.totalDegree)
  change Function.Surjective (evaluation s (deg P Q d)) at hd
  have he := (evaluation s (deg P Q d)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hd, finrank_top, Module.finrank_pi, Fintype.card_coe] at he
  have hf := (difference P Q d).finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at hf
  have hr := Submodule.finrank_mono (range_le P Q d s hs)
  have hk := (Submodule.finrank_mono (ker_le hP h d)).trans
    (relation P Q d).finrank_range_le
  have hi := dim_identity P.totalDegree Q.totalDegree d
  change Module.finrank ℝ (V (deg P Q d)) + _ = _ at hi
  omega

/-- The cardinality counts distinct affine real points, without multiplicity. -/
def Bound : Prop := ∀ P Q : Poly, P ≠ 0 → IsRelPrime P Q →
  (common P Q).Finite ∧ (common P Q).ncard ≤ P.totalDegree * Q.totalDegree

theorem bounded : Bound := by
  intro P Q hP h
  have hfin : (common P Q).Finite := by
    by_contra hInf
    obtain ⟨s,hs,hcard⟩ := Set.Infinite.exists_subset_card_eq hInf
      (P.totalDegree * Q.totalDegree + 1)
    have := finite_bound hP h s hs
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact finite_bound hP h hfin.toFinset (by simp)

/-- A version for one irreducible factor of a polynomial test curve. -/
def FactorBound : Prop := ∀ P Q : Poly, Irreducible P → ¬ P ∣ Q →
  (common P Q).Finite ∧ (common P Q).ncard ≤ P.totalDegree * Q.totalDegree

theorem factor_bound : FactorBound := by
  intro P Q hP hQ
  exact bounded P Q hP.ne_zero (hP.dvd_or_isRelPrime.resolve_left hQ)

/-- info: 'PlaneBezout.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bounded

/-- info: 'PlaneBezout.factor_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms factor_bound

end PlaneBezout
