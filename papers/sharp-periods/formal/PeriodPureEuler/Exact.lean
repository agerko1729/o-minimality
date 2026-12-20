module

public import PeriodPureEuler.Decomposition

@[expose] public section

/-! # The exterior Euler sequence on projective intersections. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureEuler
open Koszul DeRham PureTwists
variable {ι : Type} (S : Face ι)

variable [LinearOrder ι] [Fintype ι] (n : ℕ)

def upper : R S n →ₗ[ℂ] ambient S n := (inc S n).codRestrict _ (chart_mem S)
theorem inj : Injective (upper S n) := fun _ _ h => faithful S n (congrArg Subtype.val h)
theorem bij : Bijective (upper S 0) :=
  ⟨inj S 0,fun x => let ⟨y,hy⟩ := functions S x; ⟨y,Subtype.ext hy⟩⟩

def pivot := (Finset.nonempty_iff_ne_empty.mpr S.prop).choose
omit [LinearOrder ι] [Fintype ι] in
theorem pivot_mem : pivot S ∈ S.val := (Finset.nonempty_iff_ne_empty.mpr S.prop).choose_spec

def lower : ambient S (n+1) →ₗ[ℂ] R S n :=
  (Homotopy.pullLinear (split S (pivot S) (pivot_mem S)) n).comp
    (((contract S (n+1)).restrictScalars ℂ).domRestrict _)

theorem lower_at (z : ambient S (n+1)) :
    inc S n (lower S n z) = contract S (n+1) z.val := by
  obtain ⟨u,v,e⟩ := decompose S (pivot S) (pivot_mem S) n z
  change inc S n (pull _ n (contract S (n+1) z.val)) = _
  rw [e,map_add,horizontal,right,zero_add,at_inc S n v,←pull_comp,identity,pull_id,at_inc]

def lift (j : ι) (hj : j∈S.val) : R S n →ₗ[ℂ] ambient S (n+1) :=
  (((logarithm S j hj n).restrictScalars ℂ).comp (inc S n)).codRestrict _
    (fun v => log_mem S j hj (chart_mem S v))

theorem lift_at (j : ι) (hj : j∈S.val) (v : R S n) : lower S n (lift S n j hj v) = v := by
  apply faithful S n
  rw [lower_at]
  exact right S j hj n v

theorem surj : Surjective (lower S n) := fun v => ⟨_,lift_at S n (pivot S) (pivot_mem S) v⟩

theorem zero (v : R S (n+1)) : lower S n (upper S (n+1) v) = 0 := by
  apply faithful S n
  rw [map_zero,lower_at]
  exact horizontal S _ v

theorem sequence : Exact (upper S (n+1)) (lower S n) := by
  intro z
  constructor
  · intro h
    obtain ⟨u,v,e⟩ := decompose S (pivot S) (pivot_mem S) n z
    have t := lower_at S n z
    rw [h,map_zero,e,map_add,horizontal,right,zero_add] at t
    rw [←t,map_zero,add_zero] at e
    exact ⟨u,Subtype.ext e.symm⟩
  rintro ⟨v,rfl⟩
  exact zero S n v
end SharpPeriods.PureEuler
