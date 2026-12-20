module

public import PeriodCompactMotion.Transport
public import PeriodPathCocycles.Contract

@[expose] public section

/-!
# Monodromy of moving marks is the vector of absolute path integrals
-/

noncomputable section

namespace SharpPeriods.CompactMotion

open Set Filter CategoryTheory
open Cycles.Chains Cycles.Transport RelativeBetti PureCup PureDisk
open RelativePotential (RepresentsForm Potential)
open scoped Classical Topology
set_option autoImplicit false
variable {X Y : TopCat.{0}} {M : Set X} {N : Set Y}
open DeligneRational (dual)
open DelignePairWeights (forget)
open Function (Injective Surjective)
open unitInterval
variable {S A : Type} [TopologicalSpace S] [TopologicalSpace A] {G : Family S A}
  [T2Space X] {n : ℕ}
namespace Marking
variable (L : Marking G X n) {x y : S} (γ : Path x y)
open PureLocal (pull closed_pull)


open PathCocycles (Arc param time side)
def integral (f : Raw X 1) (a : Arc X) := f (a.comp time)
omit [T2Space X] in
theorem edge (f : Raw X 1) (τ : Simp X 1) : integral f (τ.comp param)=f τ := by
  unfold integral
  congr 1
  exact ContinuousMap.ext fun v => congrArg τ (PathCocycles.param_time v)

omit [T2Space X] in
theorem closed {f : Raw X 1} (u : diff f=0) : PathCocycles.Closed (integral f) := by
  intro τ
  simp only [side,edge]
  have q := three f τ
  rw [u,Pi.zero_apply] at q
  linear_combination -q

omit [T2Space X] in
theorem routes {f : Raw X 1} (u : diff f=0) : ∃ p,L.Routes γ f p ∧
    p 1-p 0=fun j => integral f ((L.mark j).comp γ.toContinuousMap) := by
  choose p hp using fun j => (closed u).interval ((L.mark j).comp γ.toContinuousMap)
  refine ⟨fun x j => p j x,fun j => funext fun τ => ?_,funext fun j => (hp j (.id _)).symm⟩
  have v := hp j (τ.comp param)
  rw [←ContinuousMap.comp_assoc,edge] at v
  simpa only [ContinuousMap.comp_apply,PathCocycles.finish,PathCocycles.origin,delta,atV,PureLocal.pull] using v

theorem integrated (h : Local.Stable G) {f : Raw X 1} (u : diff f=0) :
    move γ h (L.period x f u)=L.period y f u-L.shift y (fun j => integral f ((L.mark j).comp γ.toContinuousMap)) := by
  obtain ⟨p,g,q⟩ := L.routes γ u
  rw [L.transport γ h u g,q]

end Marking


end SharpPeriods.CompactMotion
