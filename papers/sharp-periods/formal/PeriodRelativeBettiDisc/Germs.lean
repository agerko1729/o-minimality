module

public import PeriodCurveTest.Readback
public import PeriodCurveTest.Path

@[expose] public section

/-!
# Affine meromorphic maps and their generic points
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open CurveTest CurveTest.DiscGerm Set Filter Function MvPolynomial
open scoped Classical Topology DiscGerm

/-- Only the germ at the puncture matters. No algebraicity is assumed. -/
structure Germ (A : Type) [CommRing A] [Algebra ℂ A] where
  point : ℂ → (A →ₐ[ℂ] ℂ)
  meromorphic : ∀ a, MeromorphicAt (fun z => point z a) 0

namespace Germ

variable {A : Type} [CommRing A] [Algebra ℂ A] (γ : Germ A)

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

theorem analytic [Algebra.FiniteType ℂ A] :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ a, AnalyticAt ℂ (fun w => γ.point w a) z := by
  obtain ⟨n,π,hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType ℂ A)
  let x (z : ℂ) (i : Fin n) := γ.point z (π (MvPolynomial.X i))
  have he (z : ℂ) : (γ.point z).comp π = MvPolynomial.aeval (x z) := by ext i; simp [x]
  filter_upwards [eventually_all.mpr (fun i => (γ.meromorphic (π (MvPolynomial.X i))).eventually_analyticAt)] with z hz a
  obtain ⟨p,rfl⟩ := hπ a
  have hx : AnalyticAt ℂ x z := AnalyticAt.pi hz
  exact ((AlgebraicChart.eval_analytic p _).comp hx).congr (.of_forall fun w => (DFunLike.congr_fun (he w) p).symm)

end Germ

variable {B : Type} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]

theorem models (f : B →ₐ[ℂ] K) : ∃ γ : Germ B, γ.germ = f := by
  obtain ⟨n,π,hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType ℂ B)
  let g (z : ℂ) (i : Fin n) := fn (f (π (MvPolynomial.X i))) z
  let a (z : ℂ) : Boxes.CPoly n →ₐ[ℂ] ℂ := aeval (g z)
  have he (p) : Rep (f (π p)) (fun z => a z p) := by
    induction p using MvPolynomial.induction_on with
    | C t =>
      simp only [← algebraMap_eq,AlgHom.commutes,DiscGerm.scalar]
      exact Rep.const t
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp => simp only [map_mul,a,aeval_X]; exact hp.mul (fn_rep _)
  let H := RingHom.ker π.toRingHom
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian H
  have hw : ∀ᶠ z in 𝓝[≠] (0:ℂ), H ≤ RingHom.ker (a z).toRingHom := by
    have hb (p : s) : ∀ᶠ z in 𝓝[≠] 0, a z p = 0 := by
      have h : π p = 0 := (show p.val ∈ H from hs ▸ Submodule.subset_span p.property)
      exact (he p).eq Rep.zero (by rw [h,map_zero])
    filter_upwards [eventually_all.mpr hb] with z hz
    rw [← hs,Submodule.span_le]
    exact fun p hp => hz ⟨p,hp⟩
  obtain ⟨b,hb⟩ := hw.exists
  let ξ (z : ℂ) : B →ₐ[ℂ] ℂ := if h : H ≤ RingHom.ker (a z).toRingHom then π.liftOfSurjective hπ (a z) h
      else π.liftOfSurjective hπ (a b) hb
  have hv : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ p, ξ z (π p) = a z p := by
    filter_upwards [hw] with z hz p
    rw [show ξ z = π.liftOfSurjective hπ (a z) hz from dite_eq_left hz,AlgHom.liftOfSurjective_apply]
  have hξ (x) : Rep (f x) (fun z => ξ z x) := by
    obtain ⟨p,rfl⟩ := hπ x
    exact (he p).congr (hv.mono fun _ h => (h p).symm)
  let γ : Germ B := ⟨ξ,fun x => (hξ x).meromorphic⟩
  exact ⟨γ,AlgHom.ext fun x => (γ.germ_rep x).unique (hξ x)⟩

end SharpPeriods.RelativeBetti.DiscMonodromy
