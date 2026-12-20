module

public import PeriodWeylLocalization.Factors

@[expose] public section

/-!
# Universal property of the module of fractions
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylLocalization

open SpecializationCenter AlgebraicBundleGrowth AlgebraicBundleShear WeylExtension

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
variable (P : Weyl K n M)

open Finsupp (single)
open Tower (bracket)
open MvPolynomial
variable (f : Poly K n)
variable {N : Type} [AddCommGroup N] [Module K N] (b : ℕ → M →ₗ[K] N)

def read : Two M →ₗ[K] N := Finsupp.lsum K fun k => Finsupp.lsum K fun j => falling K j k • b j

theorem read_mon (j k : ℕ) (v : M) : read b (mon K j k v) = falling K j k • b j v := by
  change read b (single k (single j v)) = _
  rw [read,Finsupp.lsum_single,Finsupp.lsum_single]
  rfl

variable (h : ∀ j v, b (j+1) (pos P f v) = b j v)

include h in
theorem read_z : (read b).comp ((source P f).x 0) = 0 := by
  refine ext_two fun j k v => ?_
  rw [LinearMap.comp_apply,LinearMap.zero_apply,z,map_add,map_smul,map_sub,read_mon,read_mon,read_mon,
    h,difference,add_smul,smul_smul,neg_mul,neg_smul]
  abel

include h in
theorem read_y : (read b).comp ((source P f).tail.d 0) = 0 := by
  refine ext_two fun j k v => ?_
  rw [LinearMap.comp_apply,LinearMap.zero_apply,dy,map_sub,map_smul,read_mon,read_mon]
  cases j with
  | zero =>
    have hz : falling K 0 (k+1) = 0 := by
      induction k with
      | zero => simp [falling]
      | succ k ih => rw [falling,ih,mul_zero]
    simp [hz]
  | succ j => rw [Nat.add_sub_cancel,Nat.cast_add_one,raising,h,smul_smul,sub_self]

theorem ext_stage {s t : Space P f →ₗ[K] N}
    (he : ∀ j v, s (stage P f j v) = t (stage P f j v)) : s = t := by
  have hu : s.comp (project P f) = t.comp (project P f) := by
    refine ext_two fun j k v => ?_
    change s (term P f j k v) = t (term P f j k v)
    rw [reduction,map_smul,map_smul,he]
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := Quotient.surj (source P f) x
  exact DFunLike.congr_fun hu v

include h in
theorem colimit : ∃! u : Space P f →ₗ[K] N, ∀ j v, u (stage P f j v) = b j v := by
  obtain ⟨u,hu⟩ := Quotient.factor (source P f) (read b)
    (fun v => DFunLike.congr_fun (read_z P f b h) v)
    (fun v => DFunLike.congr_fun (read_y P f b h) v)
  have he (j v) : u (stage P f j v) = b j v := by
    change u (Quotient.π (source P f) (mon K j 0 v)) = _
    rw [hu,read_mon,falling,one_smul]
  exact ⟨u,he,fun _ hb => ext_stage P f fun j v => (hb j v).trans (he j v).symm⟩

end SharpPeriods.WeylLocalization
