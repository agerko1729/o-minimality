module

public import PeriodRelativeBettiMonodromy.Bound

@[expose] public section

/-!
# Homotopy, changes of base point, and powers of geometric monodromy
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Monodromy

open scoped BigOperators

open Matrix Module Exponential CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods
open scoped Schemes Topology
open Set Filter Function

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) {s t u : Schemes.Point S}

theorem constant (s : Schemes.Point S) : cycles P (.refl s) = LinearEquiv.refl _ _ := by
  let D := GeometricGlobal.image P 0
  refine LinearEquiv.ext fun v => (D.dual s).injective ?_
  refine (agrees D (.refl s) v).trans ?_
  rw [Path.Homotopic.Quotient.mk_refl,parallel_refl]
  rfl

theorem concatenate (γ : Path s t) (δ : Path t u) :
    cycles P (γ.trans δ) = (cycles P γ).trans (cycles P δ) := by
  let D := GeometricGlobal.image P 0
  refine LinearEquiv.ext fun v => (D.dual u).injective ?_
  refine (agrees D (γ.trans δ) v).trans (Eq.trans ?_ (agrees D δ (cycles P γ v)).symm)
  rw [Path.Homotopic.Quotient.mk_trans,parallel_trans]
  exact congrArg (parallel D.F (.mk δ)) (agrees D γ v).symm

theorem homotopic {γ δ : Path s t} (h : γ.Homotopic δ) : cycles P γ = cycles P δ := by
  let D := GeometricGlobal.image P 0
  refine LinearEquiv.ext fun v => (D.dual t).injective ?_
  refine (agrees D γ v).trans (Eq.trans ?_ (agrees D δ v).symm)
  rw [Path.Homotopic.Quotient.eq.mpr h]

theorem reverse (γ : Path s t) : cycles P γ.symm = (cycles P γ).symm := by
  have he := homotopic P (Path.Homotopic.trans_symm γ)
  rw [concatenate,constant] at he
  refine LinearEquiv.ext fun v => ?_
  obtain ⟨w,rfl⟩ := (cycles P γ).surjective v
  rw [LinearEquiv.symm_apply_apply]
  exact DFunLike.congr_fun he w

variable {P}

theorem Bound.reverse {γ : Path s s} (h : Bound P γ) : Bound P γ.symm := by
  unfold Bound
  rw [Monodromy.reverse]
  exact inverse _ h

theorem Bound.across {γ : Path s s} {δ : Path t t} (h : Bound P γ) (a : Path s t)
    (he : (γ.trans a).Homotopic (a.trans δ)) : Bound P δ := by
  have eq := homotopic P he
  rw [concatenate,concatenate] at eq
  let f := cycles P a
  have ht : rank P s = rank P t := f.finrank_eq
  unfold Bound
  rw [← ht]
  exact quotient (cycles P γ) (cycles P δ) f.toLinearMap.toAddMonoidHom
    (fun v => DFunLike.congr_fun eq v) f.surjective h

theorem repeated {R : Type*} [Ring R] (x : R) {k n : ℕ} (h : (x^k-1)^n = 0) (m : ℕ) :
    ((x^m)^k-1)^n = 0 := by
  let y := x^k
  let z := ∑ i ∈ Finset.range m, y^i
  have e : (x^m)^k-1 = z*(y-1) := by rw [← pow_mul,mul_comm,pow_mul,geom_sum_mul]
  have he : Commute z (y-1) := (geom_sum_mul y m).trans (mul_geom_sum y m).symm
  rw [e,he.mul_pow,h,mul_zero]

end SharpPeriods.RelativeBetti.Monodromy
