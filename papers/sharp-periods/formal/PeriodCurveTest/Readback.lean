module

public import PeriodCurveTest.Meromorphic
public import PeriodCurveTest.Arc

@[expose] public section

/-!
# Conversely, meromorphic complex functions on a punctured disc give field elements
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open scoped Topology
open Filter DiscGerm HolomorphicGerm

namespace DiscGerm

theorem Rep.unique {x y : K} {f : ℂ → ℂ} (h : Rep x f) (g : Rep y f) : x = y :=
  read.injective (h.trans g.symm)

theorem represent {f : ℂ → ℂ} (hf : MeromorphicAt f 0) : ∃ x : K, Rep x f := by
  obtain ⟨n,h⟩ := hf
  have ha : AnalyticAt ℂ (fun z => z^n * f z) 0 := by simpa only [smul_eq_mul,sub_zero] using h
  have hb : inc X ^ n ≠ 0 := pow_ne_zero n (IsFractionRing.to_map_eq_zero_iff.not.mpr (coord_ne 0))
  refine ⟨_,((Rep.analytic ha).div (Rep.parameter.pow n) hb).congr ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact mul_div_cancel_left₀ _ (pow_ne_zero n hz)

theorem scalar (a : ℂ) : algebraMap ℂ K a = inc (constant a) :=
  IsScalarTower.algebraMap_apply ℂ O K a

end DiscGerm

namespace Arc

variable {A : Type} [CommRing A] [Algebra ℂ A] {c : ℝ} (γ : Arc A c)

def value (a : A) := (represent (γ.meromorphic a)).choose

theorem value_rep (a : A) : Rep (γ.value a) (fun z => γ.point z a) :=
  (represent (γ.meromorphic a)).choose_spec

def germ : A →ₐ[ℂ] K where
  toFun := γ.value
  map_zero' := (γ.value_rep 0).unique (by simp only [map_zero];exact Rep.zero)
  map_one' := (γ.value_rep 1).unique (by simp only [map_one];exact Rep.one)
  map_add' x y := (γ.value_rep _).unique (by simp only [map_add];exact (γ.value_rep x).add (γ.value_rep y))
  map_mul' x y := (γ.value_rep _).unique (by simp only [map_mul];exact (γ.value_rep x).mul (γ.value_rep y))
  commutes' a := (γ.value_rep _).unique (by simp only [AlgHom.commutes,DiscGerm.scalar];exact Rep.const a)

theorem germ_rep (a : A) : Rep (γ.germ a) (fun z => γ.point z a) := γ.value_rep a

end Arc

end SharpPeriods.CurveTest
