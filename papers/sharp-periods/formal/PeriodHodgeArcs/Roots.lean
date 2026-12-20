module

public import PeriodHodgeArcs.Coordinates
public import PeriodAlteration.Roots

@[expose] public section

/-!
# Monic relations and the correspondence of primitive roots with geometric points
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeArcs

open HodgeCurves RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
  (T : Table t) (γ : ℂ → V n)
open Alteration.Clusters (form lower)
open Alteration.Probe (factors)

def equation (a : R) (i : Fin T.m) (z : ℂ) := -coordinates T γ a (a^T.m) z i

theorem monic (a : R) {z : ℂ} (hz : γ z ∈ principal T.H) (hd : (changeBasis T γ a z).det ≠ 0)
    {x : Pt R} (hx : coords t x = γ z) : (form (fun i => equation T γ a i z)).IsRoot (x a) := by
  have h := evaluation T γ a (a^T.m) hz hd hx
  rw [map_pow] at h
  simp only [Polynomial.IsRoot,form,lower,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,equation,neg_mul,Finset.sum_neg_distrib]
  rw [← h,add_neg_cancel]

theorem ordering (a : R) {z : ℂ} (hz : γ z ∈ principal T.H) (hd : (changeBasis T γ a z).det ≠ 0)
    {v : Fin T.m → ℂ} (h : form (fun i => equation T γ a i z) = factors v) :
    ∃ x : Fin T.m → Pt R,(∀ i,coords t (x i) = γ z ∧ x i a = v i) ∧ (T.mat x).det ≠ 0 := by
  let w := fun i => (T.enum hz i).val
  have hw (i) : coords t (w i) = γ z := (T.enum hz i).prop
  have hi : Injective (fun i => w i a) := by
    apply Matrix.det_vandermonde_ne_zero_iff.mp
    rw [← vandermonde T γ a hz w hw,Matrix.det_mul]
    exact mul_ne_zero (T.det hz) hd
  have he (i) : ∃ j,w i a = v j := by
    have hr := monic T γ a hz hd (hw i)
    rw [h] at hr
    simpa only [Polynomial.IsRoot,factors,Polynomial.eval_prod,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,sub_eq_zero] using hr
  choose f hf using he
  have hb : Function.Injective f := fun i j e => hi ((hf i).trans ((congrArg v e).trans (hf j).symm))
  let e := Equiv.ofBijective f ⟨hb,Finite.surjective_of_injective hb⟩
  let x := w ∘ e.symm
  refine ⟨x,fun i => ⟨hw _,(hf _).trans (congrArg v (e.apply_symm_apply i))⟩,?_⟩
  have hn := Matrix.det_vandermonde_ne_zero_iff.mpr (show Injective (fun i => x i a) from hi.comp e.symm.injective)
  rw [← vandermonde T γ a hz x (fun i => hw _),Matrix.det_mul] at hn
  exact left_ne_zero_of_mul hn

end SharpPeriods.HodgeArcs
