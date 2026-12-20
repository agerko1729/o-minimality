module

public import PeriodMixedComparison.Cohomology

@[expose] public section

/-!
# Pushforward of analytic forms in each degree
-/

namespace SharpPeriods.AnalyticComparison

open Set Function Filter CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicBundle GeometricPeriods GeometricComparison HodgeBundles HodgeComparison HodgeSheaf AnalyticDR

set_option autoImplicit false

noncomputable section

/-!
## Dual solutions and analytic probes under a flat algebraic morphism
-/

section acDual

open scoped Classical Topology AlgebraicGeometry Schemes
open Opposite TopologicalSpace
variable {S : Schemes.Space} {M N : S.left.Modules} {F : Connection M} {G : Connection N} {f : M ⟶ N}
variable (h : RationalMorphism.Flat G F f) {x : Points S}
include h in
theorem horizontal {O : Set (Points S)} {g : DualSection N} (hg : Horizontal G O g) :
    Horizontal F O (fun y => Map.dual f y (g y)) := by
  constructor
  · intro _ p x hp hx U hu a
    simp only [Map.eval]
    exact hg.analytic p x hp hx U hu _
  intro _ p x hp hx U hu v D hd a
  simp only [Map.eval]
  rw [hg.rule p x hp hx U hu v D hd]
  exact congrArg (fun s => (g (p x)).eval s) (h U D a)

abbrev probe (a : TangentProbe G x) : TangentProbe F x :=
  ⟨a.n,a.p,a.z,a.center,a.test,a.O,a.neighborhood,fun y => Map.dual f y (a.g y),horizontal h a.flat⟩

def fibers (f : M ⟶ N) : Field M →ₗ[ℂ] Field N where
  toFun s y := Map.fiber f y (s y)
  map_add' a b := funext fun y => map_add (Map.fiber f y) (a y) (b y)
  map_smul' c a := funext fun y => map_smul (Map.fiber f y) c (a y)

include h in
theorem flat {s : Field M} (hs : s ∈ HodgeComparison.kernel F x) :
    fibers f s ∈ HodgeComparison.kernel G x :=
  fun _ ho _ hg => hs _ ho _ (horizontal h hg)

end acDual

/-!
## Pushforward of analytic forms in each degree
-/

section acForms

open scoped Classical Topology AlgebraicGeometry Schemes
open Opposite TopologicalSpace
variable {S : Schemes.Space} {M N : S.left.Modules} {F : Connection M} {G : Connection N} {f : M ⟶ N}
variable (h : RationalMorphism.Flat G F f) {x : Points S}
variable {k : ℕ}

def push (k : ℕ) : Forms F k →ₗ[ℂ] Forms G k where
  toFun s x a := s x (probe h a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pulled (s : Forms F k) (a : TangentProbe G x) :
    pull a (push h k s) = pull (probe h a) s := rfl

theorem exterior_push (s : Forms F k) :
    exterior (push h k s) = push h (k+1) (exterior s) := rfl

def coefficient (e : Term F k) : Term G k := ⟨e.m,e.u,fibers f e.b,e.w⟩

include h in
theorem validity {e : Term F k} (he : e.valid x) : (coefficient (G := G) (f := f) e).valid x :=
  ⟨flat h he.1,he.2.1,fun a => he.2.2 (probe h a)⟩

theorem expression (e : Term F k) : push h k e.eval = (coefficient (G := G) (f := f) e).eval := rfl

theorem analytic {s : Forms F k} (hs : LocalForm F k x s) : LocalForm G k x (push h k s) := by
  induction hs with
  | zero => rw [map_zero]; exact .zero
  | add _ _ a b => rw [map_add]; exact .add a b
  | smul c _ a => rw [map_smul]; exact .smul c a
  | congr _ he a => exact a.congr (he.mono fun _ e => funext fun q => congrFun e (probe h q))
  | term e he => rw [expression]; exact .term _ (he.mono fun _ v => validity h v)

end acForms

end
end SharpPeriods.AnalyticComparison
