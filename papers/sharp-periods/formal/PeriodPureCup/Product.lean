module

public import PeriodPureCup.Singular

@[expose] public section

/-! # The Alexander–Whitney product of singular one-cocycles. -/

noncomputable section

open Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureCup
open Cycles.Chains Cycles.Transport RelativeBetti
variable {X : TopCat.{0}} {n : ℕ}

theorem two (g : Raw X 0) (σ : Simp X 1) :
    diff g σ=g (face σ 0)-g (face σ 1) := by simp [diff,Fin.sum_univ_two,sign,sub_eq_add_neg]
theorem three (g : Raw X 1) (σ : Simp X 2) :
    diff g σ=g (face σ 0)-g (face σ 1)+g (face σ 2) := by
  rw [diff,Fin.sum_univ_three]
  norm_num [sign,sub_eq_add_neg]
theorem four (g : Raw X 2) (σ : Simp X 3) :
    diff g σ=g (face σ 0)-g (face σ 1)+g (face σ 2)-g (face σ 3) := by
  rw [diff,Fin.sum_univ_four]
  norm_num [sign,sub_eq_add_neg]

def prod : Raw X 1 →ₗ[ℂ] Raw X 1 →ₗ[ℂ] Raw X 2 :=
  LinearMap.mk₂ ℂ (fun f g σ => f (face σ 2)*g (face σ 0))
    (by intros; funext σ; simp [add_mul]) (by intros; funext σ; simp [mul_assoc])
    (by intros; funext σ; simp [mul_add]) (by intros; funext σ; simp [mul_left_comm])

theorem prod_eq (f g : Raw X 1) (σ : Simp X 2) :
    prod f g σ=f (face σ 2)*g (face σ 0) := rfl

theorem splice (σ : Simp X (n+2)) (i k : Fin (n+3)) (j l : Fin (n+2))
    (h : ∀t:Fin (n+1),i.succAbove (j.succAbove t)=k.succAbove (l.succAbove t)) :
    face (face σ i) j=face (face σ k) l := by
  apply ContinuousMap.ext
  intro t
  change σ (Convexity.StdSimplex.map _ (Convexity.StdSimplex.map _ t))=
    σ (Convexity.StdSimplex.map _ (Convexity.StdSimplex.map _ t))
  rw [Convexity.StdSimplex.map_map,Convexity.StdSimplex.map_map,funext h]

theorem closed {f g : Raw X 1} (hf : diff f=0) (hg : diff g=0) : diff (prod f g)=0 := by
  funext σ
  have a := congrFun hf (face σ 3)
  have b := congrFun hg (face σ 0)
  simp only [three,Pi.zero_apply] at a b
  rw [four]
  simp only [prod_eq,Pi.zero_apply,splice σ 0 3 2 0 (by decide),splice σ 1 3 2 1 (by decide),
    splice σ 2 3 2 2 (by decide),splice σ 1 0 0 0 (by decide),splice σ 2 0 0 1 (by decide)] at *
  linear_combination (g (face (face σ 0) 0)) * a - (f (face (face σ 3) 2)) * b

theorem symmetric {f g : Raw X 1} (hf : diff f=0) (hg : diff g=0) : Reads (prod f g+prod g f) 0 := by
  refine (exact_iff _).mpr ⟨fun σ => -(f σ*g σ),funext fun σ => ?_⟩
  have a := congrFun hf σ
  have b := congrFun hg σ
  simp only [three,Pi.zero_apply,Pi.add_apply,prod_eq] at *
  linear_combination -(g (face σ 1))*a - (f (face σ 0)+f (face σ 2))*b

theorem left_exact (v : Raw X 0) (g : Raw X 1) (hg : diff g=0) : Reads (prod (diff v) g) 0 := by
  refine (exact_iff _).mpr ⟨fun σ => v (face σ 1)*g σ,funext fun σ => ?_⟩
  have b := congrFun hg σ
  simp only [three,Pi.zero_apply,prod_eq,two,splice σ 0 2 1 0 (by decide),
    splice σ 1 2 1 1 (by decide)] at *
  linear_combination (v (face (face σ 2) 1))*b

end SharpPeriods.PureCup
