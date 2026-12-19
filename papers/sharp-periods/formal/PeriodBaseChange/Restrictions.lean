module

public import PeriodBaseChange.Functorial

@[expose] public section

/-!
# Factoring the algebraic action through restriction of scalars
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open AlgebraicPairs Cech

variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  (u : K →ₐ[ℂ] L) (B : Covering m L)

/-- Regard the same diagram over the old base by composition. -/
def restrict : Covering m K :=
  letI alg (i : Index m) : Algebra K (B.ring i) := ((algebraMap L (B.ring i)).comp u.toRingHom).toAlgebra
  { ring := B.ring
    alg := alg
    ideal := B.ideal
    restrict i j h := {
      toRingHom := (B.restrict i j h).toRingHom
      commutes' := fun r => (B.restrict i j h).commutes (u r) }
    id i := AlgHom.ext (fun x => DFunLike.congr_fun (B.id i) x)
    comp i j l h k := AlgHom.ext (fun x => DFunLike.congr_fun (B.comp i j l h k) x)
    along := B.along }

instance [∀ i, Algebra ℂ (B.ring i)] (i : Index m) : Algebra ℂ ((restrict u B).ring i) :=
  inferInstanceAs (Algebra ℂ (B.ring i))

/-- Enlarging the constants imposes additional differential relations. -/
def ascend : Arrow u (restrict u B) B where
  atNode _ := ⟨RingHom.id _,fun _ => rfl⟩
  along _ := le_rfl
  comm _ _ _ := rfl

variable {B} {C : Covering m L} (g : Embeddings.Hom B C)

def scalarRestrict : Embeddings.Hom (restrict u B) (restrict u C) where
  map i := { toRingHom := (g.map i).toRingHom,commutes' := fun r => (g.map i).commutes (u r) }
  along := g.along
  comm i j h := AlgHom.ext (fun x => DFunLike.congr_fun (g.comm i j h) x)

theorem scalarRestrict_closed (hg : g.Closed) : (scalarRestrict u g).Closed := hg

namespace Arrow

variable {u} {A : Covering m K} (f : Arrow u A B) (k : ℕ) (z : A.cochains.Cohomology k)

def down : Embeddings.Hom A (restrict u B) where
  map i := { toRingHom := (f.atNode i).map,commutes' := (f.atNode i).base }
  along := f.along
  comm i j h := AlgHom.ext (fun x => DFunLike.congr_fun (f.comm i j h).symm x)

def up (u : K →ₐ[ℂ] L) (a : Embeddings.Hom A (restrict u B)) : Arrow u A B where
  atNode i := ⟨(a.map i).toRingHom,(a.map i).commutes⟩
  along := a.along
  comm i j h := RingHom.ext (fun x => DFunLike.congr_fun (a.comm i j h).symm x)

theorem descend : f.induced k z = (ascend u B).induced k (f.down.induced k z) := by
  rw [← fixed_induced,← compose_induced]
  exact f.congr_induced k z _ (fun _ => rfl)

end Arrow
end SharpPeriods.RelativeBase
