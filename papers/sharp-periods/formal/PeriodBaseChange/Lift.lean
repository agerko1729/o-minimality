module

public import PeriodDeRham.Completion

@[expose] public section

/-!
# Maps of relative coordinate rings
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

variable {K L M : Type} [CommRing K] [CommRing L] [CommRing M] (τ : K →+* L)
  (A B : Type) [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]

/-- A commutative square of coordinate rings, with different
base rings on the two sides. -/
structure Lift where
  map : A →+* B
  base : ∀ r, map (algebraMap K A r) = algebraMap L B (τ r)

namespace Lift

variable {τ A B} {σ : L →+* M} {C : Type} [CommRing C] [Algebra M C]

def compose (g : Lift σ B C) (f : Lift τ A B) : Lift (σ.comp τ) A C :=
  ⟨g.map.comp f.map,fun r => (congrArg g.map (f.base r)).trans (g.base _)⟩

def fixed {D : Type} [CommRing D] [Algebra K D] (f : A →ₐ[K] D) : Lift (RingHom.id K) A D :=
  ⟨f.toRingHom,fun r => f.commutes r⟩

def identity : Lift (RingHom.id K) A A := fixed (AlgHom.id K A)

end Lift
end SharpPeriods.RelativeBase
