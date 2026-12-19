module

public import PeriodFormalComparison.Differentials
public import PeriodFormalComparison.Pair
public import PeriodLogComparison.Theorem

@[expose] public section

/-!
# Formal and ordinary comparison and branch graphs
-/

namespace SharpPeriods.FormalComparison

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Mixed origin for complementary opens of projective pairs
-/

section Open

open scoped Classical

namespace Pair

variable {m : ℕ}

variable {K : Type} [Field K] {R : Vertex m → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
  (S : Spread.Family K (Filtered.relative (Fin m)) R)

variable (p : Filtered.Projective S)

include p in
theorem projective_units : Units S := by
  obtain ⟨q,h⟩ := p
  rintro ⟨i,a⟩ g
  let X := (h i).some
  exact (X.same a a le_rfl).trans (AlgHom.ext (X.space.id a))

theorem open_units (u : Units S) : Units (LogComparison.openFamily S) := by
  intro j g
  let f := (LogComparison.openFamily S).map g
  let r := LogComparison.invert S j
  have he : f.comp r = (AlgHom.id K _).comp r := by
    change ((LogComparison.openFamily S).map g).comp (LogComparison.invert S j) = _
    rw [LogComparison.open_map,u,AlgHom.comp_id,AlgHom.id_comp]
  have hx := LogComparison.unique (LogComparison.principal S j) f.toRingHom (AlgHom.id K _).toRingHom
    (congrArg AlgHom.toRingHom he)
  exact AlgHom.ext (RingHom.congr_fun hx)

abbrev complement := realization (LogComparison.openFamily S) (open_units S (projective_units S p))

variable [Algebra ℂ K] {n : ℕ} (Q : Coframe.Coordinates ℂ K (Fin n)) (k : ℕ)

theorem realized (u : Units S) (a : Coframe.Ordinary S) (h : Mixed.Origin (S.connection Q.commuting)) :
    Mixed.Origin (intrinsic Q (FormalConnection.gauss (realization S u) k)) :=
  (reference S u a).automatic Q (invertible S u a) k h

theorem complementary : Mixed.Origin (intrinsic Q (FormalConnection.gauss (complement S p) k)) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  exact realized _ Q k _ (LogComparison.ordinary S) (LogComparison.projective p Q.commuting)

variable {A : AlgebraicPairs.Covering m K} [∀ i, Algebra.FiniteType K (A.ring i)]

theorem open_presented (g : Embeddings.Hom A (complement S p)) (h : g.Closed) :
    Mixed.Origin (intrinsic Q (FormalConnection.gauss A k)) := (quotient Q g k h).mpr (complementary S p Q k)

end Pair

end Open

/-!
## Intrinsic systems on a base stratum
-/

section Branch

open AlgebraicChart Descent
open scoped Classical

variable {m n a r : ℕ} {W : Affine n a} (S : Point.Component W) (X : Point.Equation W r)
  (A : AlgebraicPairs.Covering m S.K) [∀ i, Algebra.FiniteType S.K (A.ring i)] (k : ℕ)

abbrev system := intrinsic (Coframe.parameter S) (FormalConnection.gauss A k)

theorem geometric (h : Mixed.Origin (system S A k)) (Z : Point.Sections (system S A k) (X.atPoint S)) :
    Mixed.Geometric W X.localMatrix := Mixed.sections X S _ h Z

theorem unrestricted (hW : General.Semialgebraic W) (h : Mixed.Origin (system S A k))
    (Z : Point.Sections (system S A k) (X.atPoint S)) : GraphsOn W X.localMatrix 1 :=
  ((geometric S X A k h Z).admissible hW).unrestricted

section Probes

variable {J : Type} [Fintype J] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra S.K (R j)]
  {T : Spread.Family S.K B R} (U : Probe A T) (Z : Point.Sections (system S A k) (X.atPoint S))

theorem detected (h : Mixed.Origin (T.connection S.commutes))
    (hz : LinearIndependent S.K (fun j => (U.morph (Coframe.parameter S) k).map (Z.z j))) :
    Mixed.Geometric W X.localMatrix := Mixed.sections X S _ h (U.sections (Coframe.parameter S) k Z hz)

end Probes

variable {R : Pair.Vertex m → Type} [∀ j, CommRing (R j)] [∀ j, Algebra S.K (R j)]
  (T : Filtered.Embedded (K := S.K) Filtered.arrow R)

theorem projective (hW : General.Semialgebraic W) (Z : Point.Sections (system S (Pair.cover T) k) (X.atPoint S)) :
    GraphsOn W X.localMatrix 1 := unrestricted S X _ k hW (Pair.origin T (Coframe.parameter S) k) Z

theorem presented (hW : General.Semialgebraic W) (f : Embeddings.Hom A (Pair.cover T)) (hf : f.Closed)
    (Z : Point.Sections (system S A k) (X.atPoint S)) : GraphsOn W X.localMatrix 1 :=
  unrestricted S X A k hW (Pair.presented T (Coframe.parameter S) f hf k) Z

theorem complementary (T : Spread.Family S.K (Filtered.relative (Fin m)) R) (p : Filtered.Projective T)
    (hW : General.Semialgebraic W) (Z : Point.Sections (system S (Pair.complement T p) k) (X.atPoint S)) :
    GraphsOn W X.localMatrix 1 := unrestricted S X _ k hW (Pair.complementary T p (Coframe.parameter S) k) Z

end Branch

/-!
## Formal and ordinary comparison and branch graphs
-/

section Claims

open AlgebraicChart Descent
open scoped Classical
attribute [local instance] Coframe.termsModule

structure Claims : Prop where
  affine : ∀ (K R : Type) [Field K] [CommRing R] [Algebra K R] (_ : Spread.Smooth K R),
    Algebra.FiniteType K R ∧ Algebra.FormallySmooth K R
  comparison : ∀ (K J : Type) [Field K] [Algebra ℂ K] [CharZero K] [Fintype J] (B : Cartan.Index J)
    (R : J → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] (S : Spread.Family K B R)
    (m n : ℕ) (A E : AlgebraicPairs.Covering m K) [∀ i, Algebra.FiniteType K (A.ring i)]
    [∀ i, Algebra.FiniteType K (E.ring i)] (P : Probe A S) (Q : Coframe.Coordinates ℂ K (Fin n)) (k : ℕ)
    (f : Embeddings.Hom E A), (∀ j, Function.Bijective (P.map j)) → f.Closed →
    ∃ e : Homotopy.Cohomology E k ≃ₗ[K] P.deRham Q k,
    (∀ x, (e x).val = ((P.comp f).kahler Q k).map x) ∧
    ∀ x i, (e ((FormalConnection.gauss E k).apply (Q.component i) x)).val =
      (P.ordinary.connection Q).op i (e x).val
  projective : ∀ (K : Type) [Field K] [Algebra ℂ K] (m n : ℕ) (R : Pair.Vertex m → Type)
    [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] (T : Filtered.Embedded (K := K) Filtered.arrow R)
    (Q : Coframe.Coordinates ℂ K (Fin n)) (k : ℕ),
    Mixed.Origin (intrinsic Q (FormalConnection.gauss (Pair.cover T) k))
  open_pair : ∀ (K : Type) [Field K] [Algebra ℂ K] (m n : ℕ) (R : Pair.Vertex m → Type)
    [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] (T : Spread.Family K (Filtered.relative (Fin m)) R)
    (p : Filtered.Projective T) (Q : Coframe.Coordinates ℂ K (Fin n)) (k : ℕ),
    Mixed.Origin (intrinsic Q (FormalConnection.gauss (Pair.complement T p) k))
  branch : ∀ (m n a r : ℕ) (W : Affine n a) (S : Point.Component W) (X : Point.Equation W r)
    (A : AlgebraicPairs.Covering m S.K) [∀ i, Algebra.FiniteType S.K (A.ring i)] (k : ℕ),
    General.Semialgebraic W → Mixed.Origin (system S A k) →
    Point.Sections (system S A k) (X.atPoint S) → GraphsOn W X.localMatrix 1

theorem verified : Claims where
  affine _ _ _ _ _ P := ⟨Affine.finite P,Affine.smooth P⟩
  comparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P Q k f h g :=
    ⟨P.compare Q f k h g,P.compare_apply Q f k h g,P.compare_horizontal Q f k h g⟩
  projective _ _ _ _ _ _ _ _ T Q k := Pair.origin T Q k
  open_pair _ _ _ _ _ _ _ _ T p Q k := Pair.complementary T p Q k
  branch _ _ _ _ _ S X A _ k := unrestricted S X A k

end Claims

end
end SharpPeriods.FormalComparison
