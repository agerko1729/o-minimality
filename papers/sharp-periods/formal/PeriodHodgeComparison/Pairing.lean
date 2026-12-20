module

public import PeriodHodgeComparison.Primal

@[expose] public section

/-!
# Betti cycles and evaluation of algebraic sections
-/

noncomputable section

open Set Filter Matrix SharpPeriods.Exponential AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.HodgeComparison

open AlgebraicBundle
open scoped Schemes
open Hodge (Vec Germs)

variable {X : Schemes.Space} {M : X.left.Modules}

variable {V : Schemes.Point X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {F : Connection M} {A : Germs V}

/-- The point and germ maps induced by a comparison of local systems.
The forward map takes a Betti cohomology class to the algebraic
fiber. The two directions of the germ identity will be deduced
from a comparison of complexes. -/
structure Comparison (A : Germs V) (F : Connection M) where
  toDR : ∀ x, V x ≃ₗ[ℂ] Fibre M x
  flat : ∀ x s, s ∈ A x ↔ (fun y => toDR y (s y)) ∈ kernel F x

namespace Comparison

variable (C : Comparison A F)

def sectionClass {O : X.left.Opens} (s : Γ(M,O)) (x : Schemes.Point X) : V x :=
  (C.toDR x).symm (sectionValue s x)

def mapBack (s : Field M) := fun x => (C.toDR x).symm (s x)

theorem mapBack_mem {x} {s : Field M} (h : s ∈ kernel F x) : C.mapBack s ∈ A x := by
  apply (C.flat x _).mpr
  simpa only [mapBack, LinearEquiv.apply_symm_apply] using h

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem finite_dual (x : Schemes.Point X) : FiniteDimensional ℂ (Dual M x) := by
  obtain ⟨Z, hz⟩ := AlgebraicBundle.neighborhood M x
  exact (Z.linear x hz).symm.finiteDimensional

/-- All complex linear dual classes are allowed. -/
def cycles (x : Schemes.Point X) : Module.Dual ℂ (V x) ≃ₗ[ℂ] Dual M x :=
  let _ := finite_dual (M := M) x
  (C.toDR x).dualMap.symm.trans (Module.evalEquiv ℂ (Dual M x)).symm

theorem pair (x : Schemes.Point X) (a : V x) (b : Module.Dual ℂ (V x)) :
    C.toDR x a (C.cycles x b) = b a := by
  let _ := finite_dual (M := M) x
  have h := (C.cycles x).symm_apply_apply b
  exact LinearMap.congr_fun h a

theorem eval {O : X.left.Opens} (a : Γ(M,O)) (x : Schemes.Point X) (b : Module.Dual ℂ (V x)) :
    (C.cycles x b).eval a = b (C.sectionClass a x) := by
  rw [← C.pair x _ b, sectionClass, LinearEquiv.apply_symm_apply]
  rfl

include C in
theorem onto (x : Schemes.Point X) (a : V x) : ∃ s ∈ A x, s x = a := by
  obtain ⟨s, hs, he⟩ := kernel_onto F x (C.toDR x a)
  exact ⟨C.mapBack s, C.mapBack_mem hs, by simp [mapBack, he]⟩

end Comparison

end SharpPeriods.HodgeComparison
