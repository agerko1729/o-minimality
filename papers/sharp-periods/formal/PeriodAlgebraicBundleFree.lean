module

public import PeriodAlgebraicBundleFree.Spread
public import PeriodAlgebraicBundle

@[expose] public section

/-! # Coherent flat connections on smooth schemes -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundleFree

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry

variable {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom] [SheafOfModules.IsFinitePresentation M]

/-- The bundle construction and all its criteria, with automatic local freeness. -/
def Results (F : Connection M) : Prop :=
  letI := finite_type M
  letI := coherent F
  AlgebraicBundle.Conclusions F

theorem results (F : Connection M) : Results F := by
  let _ := finite_type M
  let _ := coherent F
  exact AlgebraicBundle.conclusions F

structure Claims : Prop where
  finite : ∀ (X : Scheme.{0}) (M : X.Modules) [SheafOfModules.IsFiniteType M] (x : X),
    Module.Finite (Stalk.ring x) (Stalk.space M x)
  spread : ∀ (X : Scheme.{0}) (M : X.Modules) [SheafOfModules.IsFinitePresentation M] (x : X)
    [Module.Free (Stalk.ring x) (Stalk.space M x)],
    ∃ (U : X.Opens) (r : ℕ), x ∈ U ∧ Nonempty (Frame.Triv M U (Fin r))
  locally_free : ∀ (X : Schemes.Space) (M : X.left.Modules) [Smooth X.hom] [SheafOfModules.IsFinitePresentation M],
    Connection M → SheafOfModules.IsLocallyFree M
  flat : ∀ (X : Schemes.Space) (M : X.left.Modules) [Smooth X.hom] [SheafOfModules.IsFinitePresentation M]
    (F : Connection M), Results F
  left : ∀ (X : Schemes.Space) (M : X.left.Modules) [Smooth X.hom] [SheafOfModules.IsFinitePresentation M]
    (D : DModule M), Results D.connection

theorem verified : Claims where
  finite _ _ _ x := Site.finite x
  spread _ M _ x _ := trivial_near M x
  locally_free _ _ _ _ := coherent
  flat _ _ _ _ := results
  left _ _ _ _ D := results D.connection

end SharpPeriods.AlgebraicBundleFree
