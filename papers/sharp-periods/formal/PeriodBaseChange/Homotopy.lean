module

public import PeriodBaseChange.Polynomial
public import PeriodHomotopy.Equivalence

@[expose] public section

/-!
# Independence under homotopy over different coefficient rings
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open AlgebraicPairs Cech Embeddings

variable {m : ℕ} {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  [CommRing M] [Algebra ℂ M] (u : K →ₐ[ℂ] L) (B : Covering m L)

instance [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ L (B.ring i)] (i : Index m) :
    IsScalarTower ℂ K ((restrict u B).ring i) :=
  IsScalarTower.of_algebraMap_eq (fun r => (IsScalarTower.algebraMap_apply ℂ L (B.ring i) r).trans
    (congrArg (algebraMap L (B.ring i)) (u.commutes r).symm))

variable {u B} {A : Covering m K} (P : Generators A)

def Arrow.Agrees (f g : Arrow u A B) := ∀ i x, (f.atNode i).map x - (g.atNode i).map x ∈ B.ideal i

/-- A homotopy over the old constants proves independence
of the lift even after imposing the new constants. -/
theorem agree [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ L (B.ring i)]
    (f g : Arrow u P.ambient B) (h : f.Agrees g) (k : ℕ) : f.induced k = g.induced k := by
  refine LinearMap.ext fun z => ?_
  rw [f.descend,g.descend,Homotopy.agree P f.down g.down h]

namespace Arrow

variable (f : Arrow u A B) (P : Generators A) (Q : Generators B) (k : ℕ)

def action : P.H k →ₛₗ[u.toRingHom] Q.H k := (f.polynomial P Q).induced k

theorem action_of (g : Arrow u P.ambient Q.ambient)
    (he : ∀ i x, Q.projection i ((g.atNode i).map x) - (f.atNode i).map (P.projection i x) ∈ B.ideal i) :
    g.induced k = f.action P Q k := by
  apply agree P
  intro i x
  change Q.projection i (_ - _) ∈ B.ideal i
  rw [map_sub,polynomial_eq]
  exact he i x

theorem action_agrees (h : Arrow u A B) (he : f.Agrees h) : f.action P Q k = h.action P Q k := by
  apply action_of
  intro i x
  rw [polynomial_eq]
  exact he i _

variable {v : L →ₐ[ℂ] M} {C : Covering m M} (g : Arrow v B C) (R : Generators C)

theorem action_comp (z : P.H k) : (g.compose f).action P R k z = g.action Q R k (f.action P Q k z) := by
  let h := (g.polynomial Q R).compose (f.polynomial P Q)
  have he : h.induced k = (g.compose f).action P R k := by
    apply action_of
    intro i x
    change R.projection i (((g.polynomial Q R).atNode i).map (((f.polynomial P Q).atNode i).map x))
      - (g.atNode i).map ((f.atNode i).map (P.projection i x)) ∈ C.ideal i
    rw [polynomial_eq,polynomial_eq,sub_self]
    exact (C.ideal i).zero_mem
  rw [← he]
  exact compose_induced _ _ _ _

end Arrow
end SharpPeriods.RelativeBase
