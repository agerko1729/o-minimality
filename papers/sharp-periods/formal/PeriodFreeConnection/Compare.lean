module

public import PeriodFreeConnection.Horizontal
public import PeriodHodgeSheaf.Comparison

@[expose] public section

/-!
# Recovering the full comparison from transport of a period basis
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.FreeConnection

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes

variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
  (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))


open HodgeSheaf HodgeComparison

variable {W : Schemes.Point (space A) → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  (E : ∀ x, W x ≃ₗ[ℂ] (Fin r → ℂ))
  (G : Rule (X := Points (space A)) (fun x => Module.Dual ℂ (W x)))

/-- Local continuation of each initial cycle, with its period equations
and locally constant pairing against the Betti cohomology germs. -/
def HorizontalRows : Prop :=
  ∀ (x : Schemes.Point (space A)) (b : W x),
    ∃ (c : ∀ y, W y) (O : Set (Schemes.Point (space A))),
      c x = b ∧ O ∈ 𝓝 x ∧ Solves D F O (fun y => E y (c y)) ∧
      ∀ s ∈ G.atPoint x, ∀ᶠ y in 𝓝 x, s y (c y) = s x b

def identify (x : Schemes.Point (space A)) : W x ≃ₗ[ℂ] Dual (sheaf A r) x :=
  (E x).trans (row x r).symm

def primal (x : Schemes.Point (space A)) : Module.Dual ℂ (W x) ≃ₗ[ℂ] Fibre (sheaf A r) x :=
  (identify E x).symm.dualMap

theorem primal_eval (x) (s : Module.Dual ℂ (W x)) (b : W x) :
    primal E x s (identify E x b) = s b := congrArg s ((identify E x).symm_apply_apply b)

variable [Smooth (space A).hom] {D F E G} (h : HorizontalRows D F E G)

include h in
theorem HorizontalRows.forward {x s} (hs : s ∈ G.atPoint x) :
    (fun y => primal E y (s y)) ∈ HodgeComparison.kernel (model D F) x := by
  intro V hV g hg
  obtain ⟨b,hb⟩ := (identify E x).surjective (g x)
  obtain ⟨c,O,hc,hO,he,hc'⟩ := h x b
  let z := fun y => E y (c y)
  have e : dual z x = g x := by change identify E x (c x) = _; rw [hc,hb]
  have f := AlgebraicBundle.unique (model D F) x hO hV he.horizontal hg e
  filter_upwards [f,hc' s hs] with y hy hu
  rw [← hy,← hb]
  exact (primal_eval E y (s y) (c y)).trans (hu.trans (primal_eval E x (s x) b).symm)

def HorizontalRows.comparison (hs : G.System) : Comparison G.atPoint (model D F) where
  toDR := primal E
  flat x s := by
    refine ⟨h.forward,fun he => ?_⟩
    obtain ⟨t,ht,l⟩ := hs.onto x (s x)
    have g := (solutions_system (model D F)).unique (h.forward ht) he (congrArg (primal E x) l)
    exact G.congr ht (g.mono fun y hy => (primal E y).injective hy)

end SharpPeriods.FreeConnection
