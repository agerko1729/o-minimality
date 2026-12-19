module

public import PeriodBaseChange.Restrictions
public import PeriodEmbeddings.Envelope

@[expose] public section

/-!
# Compatible polynomial lifts over different coefficient rings
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open AlgebraicPairs Cech Embeddings

namespace Arrow

variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {u : K →ₐ[ℂ] L} {A : Covering m K} {B D : Covering m L} (f : Arrow u A B)
  (P : Generators A) (g : Hom D B) (hg : g.Closed)

/-- Lift a change of base out of a polynomial diagram, coherently
on every intersection. -/
def lift : Arrow u P.ambient D :=
  up u (P.lift f.down (scalarRestrict u g) (scalarRestrict_closed u g hg))

theorem lift_eq (i : Index m) (x : P.Ring i) :
    g.map i (((f.lift P g hg).atNode i).map x) = (f.atNode i).map (P.projection i x) :=
  DFunLike.congr_fun (P.section_π i f.down (scalarRestrict u g) (scalarRestrict_closed u g hg)) x

variable (Q : Generators B)

def polynomial : Arrow u P.ambient Q.ambient := f.lift P Q.π Q.closed

theorem polynomial_eq (i : Index m) (x : P.Ring i) :
    Q.projection i (((f.polynomial P Q).atNode i).map x) = (f.atNode i).map (P.projection i x) :=
  f.lift_eq P Q.π Q.closed i x

theorem square_induced (k : ℕ) (z : P.ambient.cochains.Cohomology k) :
    Q.π.induced k ((f.polynomial P Q).induced k z) = f.induced k (P.π.induced k z) := by
  rw [← fixed_induced,← fixed_induced,← compose_induced,← compose_induced]
  exact congr_induced _ _ _ _ (fun i => RingHom.ext (f.polynomial_eq P Q i))

end Arrow
end SharpPeriods.RelativeBase
