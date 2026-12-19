module

public import PeriodBaseChange.Compose
public import PeriodEmbeddings.LiftAtlas

@[expose] public section

/-!
# Change of coefficient rings on a relative intersection diagram
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open AlgebraicPairs Cech

variable {m : ℕ} {K L M : Type} [CommRing K] [Algebra ℂ K]
  [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]

/-- A map of relative affine intersection diagrams over a
map of complex base rings. -/
structure Arrow (u : K →ₐ[ℂ] L) (A : Covering m K) (B : Covering m L) where
  atNode : ∀ i, Lift u.toRingHom (A.ring i) (B.ring i)
  along : ∀ i, A.ideal i ≤ (B.ideal i).comap (atNode i).map
  comm : ∀ i j h, (atNode j).map.comp (A.restrict i j h).toRingHom =
    (B.restrict i j h).toRingHom.comp (atNode i).map

namespace Arrow

variable {u : K →ₐ[ℂ] L} {v : L →ₐ[ℂ] M} {A : Covering m K} {B : Covering m L} {D : Covering m M}

def compose (g : Arrow v B D) (f : Arrow u A B) : Arrow (v.comp u) A D where
  atNode i := (g.atNode i).compose (f.atNode i)
  along i _ hx := g.along i (f.along i hx)
  comm i j h := by
    change ((g.atNode j).map.comp (f.atNode j).map).comp _ = _
    rw [RingHom.comp_assoc,f.comm,← RingHom.comp_assoc,g.comm,RingHom.comp_assoc]
    rfl

def fixed {C : Covering m K} (f : Embeddings.Hom A C) : Arrow (AlgHom.id ℂ K) A C where
  atNode i := Lift.fixed (f.map i)
  along := f.along
  comm i j h := congrArg AlgHom.toRingHom (f.comm i j h).symm

def identity (A : Covering m K) : Arrow (AlgHom.id ℂ K) A A := fixed (Embeddings.Hom.id A)

end Arrow
end SharpPeriods.RelativeBase
