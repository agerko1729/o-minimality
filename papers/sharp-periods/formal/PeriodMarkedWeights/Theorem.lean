module

public import PeriodMarkedWeights.Operator
public import PeriodMarkedWeights.Flags

@[expose] public section

/-!
# Relative monodromy on the marked-line Betti stalk
-/

noncomputable section

namespace SharpPeriods.MarkedWeights

open Set Function CategoryTheory Filter MarkedLine MarkedMotion
open scoped Topology
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {n m : ℕ} (F : Family S n m) (x : S)


open RelativeMonodromy (Relative Split)
open AdmissibleGraded (level)
open AdmissibleLog (normalized)

structure Result (γ : Path x x) : Prop where
  square : (T F γ-1)^2=0
  log : normalized 2 1 (T F γ)=N F γ
  cover : ∀ d : ℕ,normalized 2 1 ((T F γ)^d)=shear F x ((d:ℂ) • F.period γ)
  relative : ∀ d : ℕ, Relative (normalized 2 1 ((T F γ)^d)) (W F x) centers (level (W F x) centers)
  nonsplit : ∀ d : ℕ, d≠0 → F.period γ≠0 → ¬ Split (normalized 2 1 ((T F γ)^d)) (W F x)

theorem result (γ : Path x x) : Result F x γ where
  square := unipotent F γ
  log := logarithm F γ
  cover := power F γ
  relative d := by rw [power];exact relative F x _
  nonsplit d hd hg := by
    rw [power]
    exact unsplit F x _ (smul_ne_zero (Nat.cast_ne_zero.mpr hd) hg)

structure Claims : Prop where
  weights : ∀ {S : Type} [TopologicalSpace S] {n m : ℕ} (F : Family S n m) (x : S),
    (∀ j,eta (F.distinct x) j ∈ RelativeBetti.lattice (F.space.pair x) 1) ∧
    (∀ A,IsCompl (bottom F x) (graph F x A)) ∧ Function.Injective (graph F x) ∧ graph F x 0=top F x ∧
    (∀ {y : S} (γ : Path x y),(bottom F x).map (F.move γ).toLinearMap=bottom F y ∧
      ∀ A,(graph F x A).map (F.move γ).toLinearMap=graph F y (F.period γ+A)) ∧
    ∀ γ : Path x x,Result F x γ

theorem verified : Claims where
  weights F x := ⟨integral F x,complement F x,fun _ _ => unique_graph F x,graph_zero F x,
    fun γ => ⟨parallel F x γ,image F x γ⟩,result F x⟩


end SharpPeriods.MarkedWeights
