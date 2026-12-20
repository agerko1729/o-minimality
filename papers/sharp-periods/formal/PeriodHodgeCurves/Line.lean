module

public import PeriodHodgeCurves.Compact

@[expose] public section

/-!
# Polynomial identities characterize meromorphic extension across all punctures
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeCurves

variable {f : ℂ → ℂ}

def Rational (f : ℂ → ℂ) := ∃ p q : Polynomial ℂ,q ≠ 0 ∧ ∀ z,q.eval z * f z = p.eval z

theorem rational (h : Sphere f) : Rational f := by
  let t := (finite h).toFinset
  have hd (z) (hz : z ∉ t) : DifferentiableAt ℂ f z := by
    have hu : AnalyticAt ℂ f z := not_not.mp (mt (finite h).mem_toFinset.mpr hz)
    exact hu.differentiableAt
  obtain ⟨p,q,hq⟩ := CurveComparison.regular_of_meromorphic hd h.1 h.2
  obtain ⟨y,hy⟩ := t.exists_notMem
  have hn : q ≠ 0 := fun he => (hq y hy).1 (by rw [he,Polynomial.eval_zero])
  let b := ∏ z ∈ t, (Polynomial.X - Polynomial.C z)
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z _ => Polynomial.X_sub_C_ne_zero z
  refine ⟨b*p,b*q,mul_ne_zero hb hn,fun z => ?_⟩
  rw [Polynomial.eval_mul,Polynomial.eval_mul,mul_assoc]
  by_cases hz : z ∈ t
  · have he : b.eval z = 0 := by
      rw [show b = _ from rfl,Polynomial.eval_prod]
      exact Finset.prod_eq_zero hz (by simp)
    rw [he,zero_mul,zero_mul]
  rw [mul_comm (q.eval z),(eq_div_iff (hq z hz).1).mp (hq z hz).2]

theorem polynomial {z : ℂ} (h : MeromorphicAt f z) (p : Polynomial ℂ) :
    MeromorphicAt (fun w => p.eval (f w)) z := by
  induction p using Polynomial.induction_on' with
  | add p q u v =>
    simp only [Polynomial.eval_add]
    exact u.add v
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact analyticAt_const.meromorphicAt.mul (h.pow n)

theorem pull {g : ℂ → ℂ} {z : ℂ} (h : Rational f) (hg : MeromorphicAt g z) (hi : Injective g) :
    MeromorphicAt (f ∘ g) z := by
  obtain ⟨p,q,hq,eq⟩ := h
  have hs := (q.roots.toFinset.finite_toSet.preimage hi.injOn)
  refine ((polynomial hg p).div (polynomial hg q)).congr ?_
  filter_upwards [hs.toFinset.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite z)] with x hx
  have hn : q.eval (g x) ≠ 0 := by simpa [Polynomial.mem_roots hq,Polynomial.IsRoot] using hx
  exact (div_eq_iff hn).mpr ((eq _).symm.trans (mul_comm _ _))

theorem extension : Rational f ↔ Sphere f :=
  ⟨fun h => ⟨fun _ => pull h analyticAt_id.meromorphicAt injective_id,
    pull h analyticAt_id.meromorphicAt.inv inv_injective⟩,rational⟩

end SharpPeriods.HodgeCurves
