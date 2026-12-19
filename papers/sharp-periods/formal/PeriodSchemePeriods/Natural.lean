module

public import PeriodSchemePeriods.Algebras
public import PeriodSchemePeriods.Period
public import PeriodSchemePeriods.Square
public import PeriodBaseChange.Pairing

@[expose] public section

/-!
# Naturality of the intrinsic pairing for maps of scheme pairs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cycles.Transport

namespace CoverMap

variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {X Y Z W : Space}
  {p : X ⟶ affine K} {f : Y ⟶ X} {C : Cover X m}
  {q : Z ⟶ affine L} {g : W ⟶ Z} {D : Cover Z m} {u : K →ₐ[ℂ] L}
  (h : CoverMap p f C q g D u) (A : Regions C f) (B : Regions D g)
  [Algebra.FiniteType ℂ K] [Algebra.FiniteType ℂ L] [Nontrivial K] [Nontrivial L]
  (E : AffineRings.Layout (A.covering p).cochains) (F : AffineRings.Layout (B.covering q).cochains)
  {k : ℕ} (z : A.Cohomology p k)

def change : A.Cohomology p k →ₛₗ[u.toRingHom] B.Cohomology q k := (h.algebraic A B).change k

theorem values (b : Character L) (a : Character K) (he : a = b.comp u)
    (v : (singular k).obj ((bundle q F.base g).fiber (F.base.store b))) :
    (A.pairing p E z).value (E.base.store a) ((singular k).map (h.stored E.base F.base b a he) v) =
      (B.pairing q F (h.change A B z)).value (F.base.store b) v := by
  subst a
  refine (h.algebraic A B).change_pairs (A.atlas p E univ) (B.atlas q F univ) b (mem_univ _) (mem_univ _)
    (h.stored _ _ _ _ rfl) (fun i x y hy => ?_) z v
  exact (congrArg (along h.proj) hy).trans (h.points A B i x).symm

/-- On the actual scheme-theoretic fibers, algebraic pullback
and the regular pushforward of Betti classes are adjoint. -/
theorem periods (s : Point (affine L)) (c : betti q g s k) :
    A.period p E z (target (u := u) s) (h.push s k c) = B.period q F (h.change A B z) s c := by
  rw [Regions.period_eq,Regions.period_eq,h.between E.base F.base]
  exact h.values A B E F z (algebraMapOf s) _ (target_char s) (bettiEquiv q s g F.base k c)

end CoverMap
end SharpPeriods.Schemes
