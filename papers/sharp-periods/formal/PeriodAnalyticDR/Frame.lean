module

public import PeriodAnalyticDR.Evaluation

@[expose] public section

/-!
# Local expansion of a section in zero-forms
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.AnalyticDR

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeSheaf
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}

open scoped BigOperators

variable (D : AlgebraicBundle.Local F) (s : Field M)
variable {x : Points X}

/-- A single flat basis vector with its analytic coordinate in
the given section as scalar coefficient. -/
def component (i : Fin D.r) : Term F 0 where
  m := D.r
  u y j := s y (D.family (Pi.basisFun ℂ _ j) y)
  b := constantSection D (LinearMap.proj i)
  w v := empty D.r (v i)

theorem component_section (i : Fin D.r) :
    (component D s i).zeroSection x =
      s x (D.family (Pi.basisFun ℂ _ i) x) • constantSection D (LinearMap.proj i) x := by
  unfold Term.zeroSection component
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem expand (hx : x ∈ D.O) : (∑ i, (component D s i).zeroSection) x = s x := by
  rw [Finset.sum_apply]
  apply (D.basis x hx).dualMap.injective
  apply (Pi.basisFun ℂ (Fin D.r)).ext
  intro j
  change (∑ i, (component D s i).zeroSection x) (D.basis x hx (Pi.basisFun ℂ _ j)) =
    s x (D.basis x hx (Pi.basisFun ℂ _ j))
  rw [D.eqn, LinearMap.sum_apply]
  simp_rw [component_section, LinearMap.smul_apply, constant_eval _ _ hx]
  simp [Pi.basisFun_apply, Pi.single_apply]

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem component_valid (hx : x ∈ D.O) (hs : Holomorphic F x s) (i : Fin D.r) :
    (component D s i).valid x := by
  refine ⟨constant_mem D hx _, ?_, fun a => analyticAt_pi_iff.mpr fun j => ?_⟩
  · exact ((empty D.r).toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp
      ((ContinuousLinearMap.proj i : Vec D.r →L[ℂ] ℂ).analyticAt _)
  · exact hs ⟨a.n, a.p, a.z, a.center, a.test, D.O, D.opened.mem_nhds hx, _,
      D.flat (Pi.basisFun ℂ _ j)⟩

/-- Every holomorphic section is a zero-form, also in rank zero. -/
theorem coordinates (hs : ∀ᶠ y in 𝓝 x, Holomorphic F y s) :
    LocalForm F 0 x (sectionForm F s) := by
  obtain ⟨C, hx, _⟩ := AlgebraicBundle.solutions F x Filter.univ_mem
  have h (i : Fin C.r) : (component C s i).eval ∈ (omega F 0).atPoint x :=
    LocalForm.term _ ((C.opened.eventually_mem hx).and hs |>.mono fun _ h => component_valid C s h.1 h.2 i)
  have H : LocalForm F 0 x (∑ i, (component C s i).eval) :=
    Submodule.sum_mem _ (fun i _ => h i)
  apply H.congr
  filter_upwards [C.opened.mem_nhds hx] with y hy
  simp_rw [← Term.zero_form]
  rw [← map_sum]
  exact congrArg (scalar F y) (expand C s hy)

end SharpPeriods.AnalyticDR
