module

public import PeriodCurveTest.Algebraicity
public import PeriodHodge.Fundamental

@[expose] public section

/-!
# Analytic arcs of complex points associated to maps into curve function fields
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open scoped Topology Classical
open Filter DiscGerm MvPolynomial HolomorphicGerm

variable {R L B : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
  [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
  [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
  {T : Trait ℂ R L} (V : Expansion T) (f : B →ₐ[ℂ] L)

theorem small {p : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] 0, p z) :
    ∀ᶠ c in atBot, ∀ z : ℂ, z ≠ 0 → ‖z‖ < Real.exp c → p z := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  filter_upwards [Real.tendsto_exp_atBot.eventually (eventually_lt_nhds hr)] with c hc z hz hn
  exact hh (by rw [dist_zero_right]; exact hn.trans hc) hz

namespace Expansion

/-- A finite presentation gives simultaneous evaluation of all
regular functions on a single disc. -/
theorem points : ∃ ξ : ℂ → (B →ₐ[ℂ] ℂ),
    (∀ a, Rep (V.field (f a)) (fun z => ξ z a)) ∧
    ∀ᶠ z in 𝓝[≠] 0, ∀ a, AnalyticAt ℂ (fun w => ξ w a) z := by
  obtain ⟨n,π,hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType ℂ B)
  let g (z : ℂ) (i : Fin n) := fn (V.field (f (π (MvPolynomial.X i)))) z
  let a (z : ℂ) : Boxes.CPoly n →ₐ[ℂ] ℂ := aeval (g z)
  have he (p) : Rep (V.field (f (π p))) (fun z => a z p) := by
    induction p using MvPolynomial.induction_on with
    | C t =>
      simp only [← algebraMap_eq,AlgHom.commutes,V.constant_eq]
      exact Rep.const t
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp => simp only [map_mul,a,aeval_X]; exact hp.mul (fn_rep _)
  let H := RingHom.ker π.toRingHom
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian H
  have hw : ∀ᶠ z in 𝓝[≠] (0:ℂ), H ≤ RingHom.ker (a z).toRingHom := by
    have hb (p : s) : ∀ᶠ z in 𝓝[≠] 0, a z p = 0 := by
      have h : π p = 0 := (show p.val ∈ H from hs ▸ Submodule.subset_span p.property)
      exact (he p).eq Rep.zero (by rw [h,map_zero,map_zero])
    filter_upwards [eventually_all.mpr hb] with z hz
    rw [← hs,Submodule.span_le]
    exact fun p hp => hz ⟨p,hp⟩
  obtain ⟨b,hb⟩ := hw.exists
  let ξ (z : ℂ) : B →ₐ[ℂ] ℂ := if h : H ≤ RingHom.ker (a z).toRingHom then π.liftOfSurjective hπ (a z) h
      else π.liftOfSurjective hπ (a b) hb
  have hv : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ p, ξ z (π p) = a z p := by
    filter_upwards [hw] with z hz p
    rw [show ξ z = π.liftOfSurjective hπ (a z) hz from dite_eq_left hz,AlgHom.liftOfSurjective_apply]
  refine ⟨ξ,fun x => ?_,?_⟩
  · obtain ⟨p,rfl⟩ := hπ x
    exact (he p).congr (hv.mono fun _ h => (h p).symm)
  · have hy (i : Fin n) : ∀ᶠ z in 𝓝[≠] 0, AnalyticAt ℂ (fun w => g w i) z :=
      (fn_rep _).meromorphic.eventually_analyticAt
    filter_upwards [eventually_all.mpr hy,localize hv] with z hy hv x
    obtain ⟨p,rfl⟩ := hπ x
    have hh : AnalyticAt ℂ g z := AnalyticAt.pi hy
    exact ((AlgebraicChart.eval_analytic p _).comp hh).congr (hv.mono fun _ h => (h p).symm)

theorem arcs : ∀ᶠ c in atBot, ∃ A : Arc B c, ∀ x, Rep (V.field (f x)) (fun z => A.point z x) := by
  obtain ⟨ξ,hξ,he⟩ := V.points f
  filter_upwards [small he] with c hc
  exact ⟨⟨ξ,fun x z hz hs => hc z hz hs x,fun x => (hξ x).meromorphic,fun x => V.algebraic (hξ x)⟩,hξ⟩

omit [Algebra.FiniteType ℂ B] in
theorem pulls {c : ℝ} (A : Arc B c) (h : ∀ x, Rep (V.field (f x)) (fun z => A.point z x))
    {n r : ℕ} (u : Fin n → B) (Y : Fin n → Matrix (Fin r) (Fin r) B) (i j : Fin r) :
    Rep (V.field (T.matrix u Y f.toRingHom i j)) (fun z => A.matrix u Y z i j) := by
  simp only [Trait.matrix,map_sum,map_mul]
  exact Rep.sum _ (fun k _ => (V.logarithmic (h (u k))).mul (h (Y k i j)))

end Expansion

end SharpPeriods.CurveTest
