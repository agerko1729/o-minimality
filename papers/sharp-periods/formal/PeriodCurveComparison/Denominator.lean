module

public import PeriodCurveComparison.Arithmetic

@[expose] public section

/-!
# Common denominators with the prescribed set of punctures
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

open Horizontal.Principal Descent SharpPeriods.Lattice
variable {s : Finset ℂ} {r : ℕ}

def multi : Polynomial ℂ →+* Boxes.CPoly 1 := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)

theorem eval_multi (x : Fin 1 → ℂ) (p : Polynomial ℂ) :
    MvPolynomial.eval x (multi p) = p.eval (x 0) := by
  have h : (MvPolynomial.eval x).comp multi = Polynomial.evalRingHom (x 0) := by
    apply Polynomial.ringHom_ext <;> simp [multi]
  exact DFunLike.congr_fun h p

theorem lift_multi (p : Polynomial ℂ) : algebraMap (Boxes.CPoly 1) L (multi p) = lift p := by
  have h : (algebraMap (Boxes.CPoly 1) L).comp multi = lift := by
    apply Polynomial.ringHom_ext <;> simp [lift,multi,coefficients,Nil.pos]
  exact DFunLike.congr_fun h p

theorem lift_ne {p : Polynomial ℂ} {z : ℂ} (h : p.eval z ≠ 0) : lift p ≠ 0 := by
  rw [← lift_multi, map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  intro hp
  apply h
  rw [← eval_multi (fun _ => z),hp,map_zero]

def punctures (s : Finset ℂ) := ∏ z ∈ s, (Polynomial.X - Polynomial.C z)

theorem punctures_ne (z : ℂ) : (punctures s).eval z ≠ 0 ↔ z ∉ s := by
  change Polynomial.evalRingHom z (punctures s) ≠ 0 ↔ _
  simp [punctures,Finset.prod_ne_zero_iff,sub_ne_zero]

theorem common {ι : Type} [Fintype ι] (f : ι → ℂ → ℂ) (a : ι → L)
    (h : ∀ i, Represents s (f i) (a i)) :
    ∃ (q : Polynomial ℂ) (p : ι → Polynomial ℂ),
      (∀ z, q.eval z ≠ 0 ↔ z ∉ s) ∧ (∀ i z, z ∉ s → f i z = (p i).eval z / q.eval z) ∧
        ∀ i, a i = lift (p i) / lift q := by
  choose p q he ha using h
  let d := (∏ i, q i) * punctures s
  have hd (z) : d.eval z ≠ 0 ↔ z ∉ s := by
    rw [show d.eval z = (∏ i, (q i).eval z) * (punctures s).eval z from by
      change Polynomial.evalRingHom z d = _
      rw [show d = (∏ i, q i) * punctures s from rfl, map_mul,map_prod]
      rfl]
    rw [mul_ne_zero_iff,punctures_ne]
    exact ⟨And.right,fun hz => ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => (he i z hz).1),hz⟩⟩
  have hu (i) : q i ∣ d := (Finset.dvd_prod_of_mem q (Finset.mem_univ i)).mul_right _
  choose b hb using hu
  have hn i z (hz : z ∉ s) : (b i).eval z ≠ 0 := by
    have ht := (hd z).mpr hz
    rw [hb i,Polynomial.eval_mul] at ht
    exact right_ne_zero_of_mul ht
  refine ⟨d,fun i => p i * b i,hd,fun i z hz => ?_,fun i => ?_⟩
  · rw [hb i,Polynomial.eval_mul,Polynomial.eval_mul,mul_div_mul_right _ _ (hn i z hz)]
    exact (he i z hz).2
  · obtain ⟨z,hz⟩ := s.exists_notMem
    rw [hb i,map_mul,map_mul,mul_div_mul_right _ _ (lift_ne (hn i z hz))]
    exact ha i

end SharpPeriods.CurveComparison
