module

public import PeriodThickening.Reduction
public import PeriodFormalComparison.Connection

@[expose] public section

/-!
# Mixed geometric origin only depends on the reduced algebraic pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Thickening

open scoped BigOperators

open AlgebraicPairs Embeddings

variable {K : Type} [Field K] [Algebra ℂ K] {m n : ℕ}
  (Q : Coframe.Coordinates ℂ K (Fin n)) (A : Covering m K)
  [∀ i, Algebra.FiniteType K (A.ring i)] (k : ℕ)

abbrev system := FormalComparison.intrinsic Q (FormalConnection.gauss A k)

variable {A} {B : Covering m K} [∀ i, Algebra.FiniteType K (B.ring i)] (f : Hom A B)

def restriction : Mixed.Hom (system Q A k) (system Q B k) where
  map := Homotopy.functor f k
  rule i x := (FormalConnection.natural (Q.component i) k f x).symm

theorem origin (h : Thick f) : Mixed.Origin (system Q A k) ↔ Mixed.Origin (system Q B k) :=
  ⟨(restriction Q k f).image (h.bijective k).2,(restriction Q k f).subspace (h.bijective k).1⟩

variable (A)

theorem reduced_origin : Mixed.Origin (system Q A k) ↔ Mixed.Origin (system Q (reduced A) k) :=
  origin Q k (reduce A) (thick A)

end SharpPeriods.Thickening
