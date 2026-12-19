module

public import PeriodFormalComparison.Theorem
public import PeriodFormalPair.Comparison
public import PeriodFormalPair.Single

@[expose] public section

/-!
# Intrinsic cohomology, horizontality and independent presentations of the two parts
-/

namespace SharpPeriods.FormalPair

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Changing the affine cover of an algebraic pair
-/

section Refinement

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

variable {l : ℕ} {K : Type} [Field K] [Algebra ℂ K] {A : Covering m K} {B : Covering l K}
  [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]

variable {n : ℕ} (Q : Coframe.Coordinates ℂ K (Fin n)) (f : Fin l → Fin m) (b : Hom (Refinement.shift A f) B) (k : ℕ)

def refinement : Mixed.Hom (system Q A k) (system Q B k) :=
  ⟨Refinement.intrinsic f b k,fun i x => (FormalConnection.horizontal (Q.component i) f b x).symm⟩

theorem cover_equivalence (h : Function.Bijective (Refinement.intrinsic f b k)) :
    Mixed.Origin (system Q A k) ↔ Mixed.Origin (system Q B k) :=
  ⟨(refinement Q f b k).image h.2,(refinement Q f b k).subspace h.1⟩

theorem descends (h : Function.Injective (Refinement.intrinsic f b k))
    (hx : Mixed.Origin (system Q (absolute B) k)) (hy : Mixed.Origin (system Q (closedPart B) (k-1))) :
    Mixed.Origin (system Q A k) :=
  (refinement Q f b k).subspace h (origin Q B k hx hy)

end Refinement

/-!
## Intrinsic branch graphs from the two absolute pieces
-/

section Graphs

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

open AlgebraicChart Descent
variable {n a r : ℕ} {W : Affine n a} (S : Point.Component W) (A : Covering m S.K)
  [∀ i, Algebra.FiniteType S.K (A.ring i)] (k : ℕ) (P : Point.Equation W r)
  (Z : Point.Sections (system (Coframe.parameter S) A k) (P.atPoint S))

include Z in
theorem unrestricted (hs : General.Semialgebraic W)
    (h : Mixed.Origin (system (Coframe.parameter S) (absolute A) k))
    (g : Mixed.Origin (system (Coframe.parameter S) (closedPart A) (k-1))) : GraphsOn W P.localMatrix 1 :=
  FormalComparison.unrestricted S P A k hs (origin (Coframe.parameter S) A k h g) Z

include Z in
theorem complementary {R T : Koszul.Face (Fin m) → Type} [∀ i, CommRing (R i)] [∀ i, CommRing (T i)]
    [∀ i, Algebra S.K (R i)] [∀ i, Algebra S.K (T i)] (hs : General.Semialgebraic W)
    (U : Spread.Family S.K (Koszul.index (Fin m)) R) (V : Spread.Family S.K (Koszul.index (Fin m)) T)
    (X : Proper.Atlas U) (Y : Proper.Atlas V) (f : Single.Presentation (LogComparison.openFamily U) A)
    (g : Single.Presentation (LogComparison.openFamily V) (repeatPart A)) : GraphsOn W P.localMatrix 1 :=
  FormalComparison.unrestricted S P A k hs (Single.complementary U (Coframe.parameter S) V k f g X Y) Z

end Graphs

/-!
## Intrinsic cohomology, horizontality and independent presentations of the two parts
-/

section Claims

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

structure Claims : Prop where
  sequence : ∀ (K : Type) [Field K] [Algebra ℂ K] (m : ℕ) (A : Covering m K) [∀ i, Algebra.FiniteType K (A.ring i)]
    (k : ℕ), Function.Injective (into A 0) ∧ (out A k).ker = (into A k).range ∧
    (delta A k).ker = (out A k).range ∧ (into A (k+1)).ker = (delta A k).range
  connecting : ∀ (K : Type) [Field K] [Algebra ℂ K] (m : ℕ) (A : Covering m K) [∀ i, Algebra.FiniteType K (A.ring i)]
    (k : ℕ) (τ : Derivation ℂ K K) (z : Y A k),
    delta A k ((FormalConnection.gauss (closedPart A) k).apply τ z) = (FormalConnection.gauss A (k+1)).apply τ (delta A k z)
  pair : ∀ (K : Type) [Field K] [Algebra ℂ K] (m : ℕ) (A : Covering m K) [∀ i, Algebra.FiniteType K (A.ring i)]
    (n : ℕ) (Q : Coframe.Coordinates ℂ K (Fin n)) (k : ℕ),
    Mixed.Origin (system Q (absolute A) k) → Mixed.Origin (system Q (closedPart A) (k-1)) → Mixed.Origin (system Q A k)
  open_parts : ∀ (K : Type) [Field K] [Algebra ℂ K] (m : ℕ) (A : Covering m K) [∀ i, Algebra.FiniteType K (A.ring i)]
    (n : ℕ) (Q : Coframe.Coordinates ℂ K (Fin n)) (k : ℕ)
    (R V : Koszul.Face (Fin m) → Type) [∀ i, CommRing (R i)] [∀ i, CommRing (V i)]
    [∀ i, Algebra K (R i)] [∀ i, Algebra K (V i)] (S : Spread.Family K (Koszul.index (Fin m)) R)
    (T : Spread.Family K (Koszul.index (Fin m)) V),
    Single.Presentation (LogComparison.openFamily S) A → Single.Presentation (LogComparison.openFamily T) (repeatPart A) →
    Proper.Atlas S → Proper.Atlas T → Mixed.Origin (system Q A k)

theorem verified : Claims where
  sequence _ _ _ _ A _ k := ⟨injective A,exact_sequence A k⟩
  connecting _ _ _ _ A _ k := horizontal A k
  pair _ _ _ _ A _ _ Q k := origin Q A k
  open_parts _ _ _ _ _ _ _ Q k _ _ _ _ _ _ S T := Single.complementary S Q T k

end Claims

end
end SharpPeriods.FormalPair
