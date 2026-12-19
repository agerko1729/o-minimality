module

public import PeriodBaseChange.Choices
public import PeriodHomotopy

@[expose] public section

/-!
# Action on intrinsic formal de Rham classes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open AlgebraicPairs Cech Embeddings

namespace Arrow

variable {m : ℕ} {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  [CommRing M] [Algebra ℂ M] {u : K →ₐ[ℂ] L} {v : L →ₐ[ℂ] M}
  {A : Covering m K} {B : Covering m L} {C : Covering m M}
  [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType L (B.ring i)]
  [∀ i, Algebra.FiniteType M (C.ring i)] (f : Arrow u A B) (g : Arrow v B C) (k : ℕ)

/-- Intrinsic pullback of formal de Rham classes as the
coefficient ring changes. -/
def change : Homotopy.Cohomology A k →ₛₗ[u.toRingHom] Homotopy.Cohomology B k :=
  f.action (generators A) (generators B) k

theorem change_id (x : Homotopy.Cohomology A k) : (identity A).change k x = x := by
  rw [change,canonical_action,Generators.canonical_self]
  rfl

theorem change_comp (x : Homotopy.Cohomology A k) :
    (g.compose f).change k x = g.change k (f.change k x) :=
  f.action_comp _ _ _ _ _ _

theorem change_agrees (h : Arrow u A B) (he : f.Agrees h) : f.change k = h.change k :=
  f.action_agrees _ _ _ _ he

theorem change_fixed {D : Covering m K} [∀ i, Algebra.FiniteType K (D.ring i)] (a : Hom A D)
    (x : Homotopy.Cohomology A k) : (fixed a).change k x = Homotopy.functor a k x :=
  fixed_action _ _ _ _ _

theorem change_of (P : Generators A) (Q : Generators B) (x : P.H k) :
    f.change k (P.canonical (generators A) k x) = Q.canonical (generators B) k (f.action P Q k x) :=
  f.choices _ _ _ _ _ _

end Arrow
end SharpPeriods.RelativeBase
