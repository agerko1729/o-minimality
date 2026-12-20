module

public import PeriodAlgebraicBundleGrid.Assembly

@[expose] public section

/-! # Arithmetic descent and comparison for finite filtrations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrid

open AlgebraicBundleGM AlgebraicBundleLine
structure Claims : Prop where
  descent : ∀ {J B : Type} [Fintype J] [CommRing B] [Algebra ℂ B] {n : ℕ}
    (D : Coframe.Coordinates ℂ B (Fin n)) (w : Flag J)
    (X Y : J → System) (A C : System) (G : ∀ j,Family D (X j) (Y j))
    (U : Layers X w A) (T : Layers Y w C) (g : Compatible G U T),
    (∀ i,(G i).Regular) → (combine G U T g).Regular
  quasi : ∀ {J : Type} [Fintype J] (w : Flag J)
    (X Y : J → System) (A C : System)
    (U : Layers X w A) (T : Layers Y w C)
    (p : Map A C) (q : ∀ i,Map (X i) (Y i)),
    (∀ i v,T.at' i (p.f v) = (q i).f (U.at' i v)) →
    (∀ i,Bijective (q i).h) → Bijective p.h

theorem verified : Claims where
  descent _ _ _ _ _ _ G U T g h := regular G U T g h
  quasi _ _ _ _ _ U T p q h g := comparison U T p q h g

end SharpPeriods.AlgebraicBundleGrid
