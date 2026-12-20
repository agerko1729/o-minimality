module

public import PeriodAnalyticDR.Exterior

@[expose] public section

/-!
# Evaluation of degree zero and one in horizontal frames
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.AnalyticDR

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeSheaf
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}


open ContinuousAlternatingMap

abbrev empty (n : ℕ) : ℂ ≃ₗᵢ[ℂ] Form n 0 :=
  constOfIsEmptyLIE ℂ (Vec n) ℂ (Fin 0)

abbrev single (n : ℕ) : (Vec n →L[ℂ] ℂ) ≃ₗᵢ[ℂ] Form n 1 :=
  ofSubsingletonLIE (0 : Fin 1)

/-- Evaluation in degree zero uses just the horizontal covector
at the center. -/
def scalar (F : Connection M) (x : Points X) : Fibre M x →ₗ[ℂ] Value F 0 x where
  toFun v a := empty a.n (v (a.g x))
  map_add' v w := funext fun a => map_add (empty a.n) (v (a.g x)) (w (a.g x))
  map_smul' c v := funext fun a => map_smul (empty a.n) c (v (a.g x))

def sectionForm (F : Connection M) : Field M →ₗ[ℂ] Forms F 0 where
  toFun s x := scalar F x (s x)
  map_add' s t := funext fun x => map_add (scalar F x) (s x) (t x)
  map_smul' c s := funext fun x => map_smul (scalar F x) c (s x)

variable {x : Points X}

def Term.zeroSection (e : Term F 0) : Field M :=
  fun x => (empty e.m).symm (e.w (e.u x)) • e.b x

theorem Term.zero_form (e : Term F 0) : sectionForm F e.zeroSection = e.eval := by
  funext x a
  ext v
  change (e.w (e.u x)) _ * e.b x (a.g x) = e.b x (a.g x) * (e.w (e.u x)) _
  rw [mul_comm]
  exact congrArg (fun u => e.b x (a.g x) * (e.w (e.u x)) u) (Subsingleton.elim _ _)

theorem Term.zero_analytic (e : Term F 0) (h : e.valid x) : Holomorphic F x e.zeroSection := by
  intro a
  have hw : AnalyticAt ℂ e.w ((e.u ∘ a.p) a.z) := by
    rw [Function.comp_apply, a.center]
    exact h.2.1
  exact (((empty e.m).symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp
    (hw.comp (h.2.2 a))).mul ((closed_of_kernel F h.1).1 a)

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem scalar_injective (F : Connection M) (x : Points X) : Function.Injective (scalar F x) := by
  intro v w h
  ext g
  obtain ⟨D, hx, _⟩ := AlgebraicBundle.solutions F x Filter.univ_mem
  obtain ⟨u, he⟩ := (D.basis x hx).surjective g
  rw [D.eqn] at he
  let a : TangentProbe F x :=
    ⟨0, fun _ => x, 0, rfl, ⟨continuousAt_const, fun _ _ _ => analyticAt_const⟩,
      D.O, D.opened.mem_nhds hx, _, D.flat u⟩
  rw [← he]
  exact (empty 0).injective (congrFun h a)

theorem first (s : Field M) (a : TangentProbe F x) :
    exterior (sectionForm F s) x a = single a.n (a.covariant s) := by
  have h : pull a (sectionForm F s) =ᶠ[𝓝 a.z] fun z => empty a.n (a.read s z) := by
    filter_upwards [valid_near a] with z hz
    rw [pull, dite_eq_left hz]
    rfl
  exact h.extDeriv_eq.trans (extDeriv_constOfIsEmpty (a.read s) a.z)

end SharpPeriods.AnalyticDR
