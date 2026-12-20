module

public import PeriodPureEuler.Basis
public import PeriodPureProj.Normal
public import PeriodHomotopy.NaturalRate

@[expose] public section

/-! # Local retraction onto the ratio chart. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureEuler
open Koszul DeRham PureTwists
variable {ι : Type} (S : Face ι)

variable (j : ι) (hj : j∈S.val)
abbrev r (i : ι) : U S := Proj.frac ℂ (q ι) S i j hj
def normal : B ι →ₐ[ℂ] U S := MvPolynomial.aeval (r S j hj)
theorem normal_at (i : ι) : normal S j hj (q ι i) = r S j hj i := MvPolynomial.aeval_X ..

theorem pivot_unit : IsUnit (normal S j hj (J S)) := by
  change IsUnit (normal S j hj (∏i ∈ S.val,q ι i))
  rw [map_prod]
  refine IsUnit.prod_iff.mpr fun i hi => ?_
  rw [normal_at]
  exact IsUnit.of_mul_eq_one (r S i hi j) ((Proj.frac_mul ..).trans (Proj.frac_self ..))

def split : D S →ₐ[ℂ] U S := IsLocalization.Away.liftAlgHom (J S) (pivot_unit S j hj)

theorem identity : (split S j hj).comp (U S).val = AlgHom.id ℂ (U S) := by
  refine PureProj.pivot_ext _ _ _ _ j hj fun i => ?_
  exact (PureProj.normalized _ _ (normal S j hj) (pivot_unit S j hj) i j hj
    ((normal_at S j hj j).trans (Proj.frac_self ..))).trans (normal_at S j hj i)

def inc (n : ℕ) : R S n →ₗ[ℂ] A S n := Homotopy.pullLinear (U S).val n

theorem at_inc (n : ℕ) (x : R S n) : inc S n x = pull (U S).val n x := rfl
theorem scale (n : ℕ) (a : U S) (x : R S n) : inc S n (a • x) = a.val • inc S n x :=
  pull_smul ..

theorem push (n : ℕ) (a : U S) (x : R S n) :
    inc S (n+1) (wedge ℂ a n x) = wedge ℂ a.val n (inc S n x) :=
  Homotopy.pull_wedge ..

theorem faithful (n : ℕ) : Injective (inc S n) := by
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr S.prop
  refine LeftInverse.injective (g:=pull (split S i hi) n) fun x => ?_
  rw [at_inc,←pull_comp,identity,pull_id]

end SharpPeriods.PureEuler
