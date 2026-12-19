module

public import PeriodHomotopy.Equivalence

@[expose] public section

/-!
# Relative de Rham cohomology of a finite affine diagram

The diagram may consist of the singular coordinate
algebras themselves. The polynomial embeddings are
chosen internally. The canonical identifications
commute with integration.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.AffineRings SharpPeriods.Embeddings
open Set
open scoped Classical

namespace SharpPeriods.Homotopy

variable {m k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K]
    (A B C : Covering m K) [∀ i, Algebra.FiniteType K (A.ring i)]
    [∀ i, Algebra.FiniteType K (B.ring i)] [∀ i, Algebra.FiniteType K (C.ring i)]

abbrev Cohomology (k : ℕ) := (generators A).H k

def identify (P : Generators A) (k : ℕ) : P.H k ≃ₗ[K] Cohomology A k := P.canonical (generators A) k

variable {A B C}

def functor (f : Hom A B) (k : ℕ) : Cohomology A k →ₗ[K] Cohomology B k :=
  (generators A).action (generators B) f k

theorem id : functor (Hom.id A) k = LinearMap.id := (generators A).action_id

theorem comp (f : Hom A B) (g : Hom B C) : functor (g.comp f) k = (functor g k).comp (functor f k) :=
  (generators A).action_comp (generators B) (generators C) f g

theorem closed (f : Hom A B) (h : f.Closed) : Function.Bijective (functor f k) :=
  ((generators A).equivalence (generators B) f h k).bijective

theorem congruent_maps (f g : Hom A B) (h : f.Agrees g) : functor f k = functor g k :=
  (generators A).action_agrees (generators B) f h

variable [Nontrivial K] [Algebra.FiniteType ℂ K] [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    {E : Layout A.cochains} {X : Type} [TopologicalSpace X] {D : Cycles.Transport.Bundle E.base.Ambient X}
    {U : Set E.base.Ambient} {F : Family D U m} (H : A.Atlas E F)

def pairing (z : Cohomology A k) := ((generators A).atlas H).pairing z

theorem independent (P : Generators A) (z : P.H k) :
    pairing H (identify A P k z) = (P.atlas H).pairing z := P.independent (generators A) H z

theorem restriction (z : Cohomology A k) :
    H.pairing ((generators A).π.induced k z) = pairing H z := (generators A).restriction H z

theorem bounded (z : Cohomology A k) : ∃ d, AlgebraicPairs.Bounded U (pairing H z) d :=
  ((generators A).atlas H).bounded z

variable [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]
    {R : Frames B} (W : B.Atlas (Embeddings.layout B E.base R) F) (f : Hom A B)

theorem natural (h : ∀ i x, H.chart i (f.point i x) = W.chart i x) (z : Cohomology A k) :
    pairing W (functor f k z) = pairing H z := by
  rw [← restriction,← restriction]
  have he := DFunLike.congr_fun ((generators A).natural (generators B) f (k := k)) z
  exact (congrArg (fun y => W.pairing y) he).trans (f.same (R := E.space) H W h _)

end SharpPeriods.Homotopy

end

/-!
## Independence of polynomial embeddings

Functoriality and the canonical identifications
hold for cohomology, before evaluation on any
Betti class.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles SharpPeriods.Cech SharpPeriods.AffineRings SharpPeriods.AlgebraicPairs
open SharpPeriods.Embeddings

namespace SharpPeriods.Homotopy

def Claims : Prop :=
  (∀ (m : ℕ) (K : Type) [CommRing K] [Algebra ℂ K] (A B : Covering m K)
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]
    (P : Generators A) (f g : Hom P.ambient B), f.Agrees g → ∀ k, f.induced k = g.induced k) ∧
  (∀ (m : ℕ) (K : Type) [CommRing K] [Algebra ℂ K] (A B : Covering m K)
    [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]
    (f : Hom A B) (k : ℕ), f.Closed → Function.Bijective (functor f k)) ∧
  (∀ (m : ℕ) (K : Type) [CommRing K] [Algebra ℂ K] (A : Covering m K)
    (P Q R : Generators A) (k : ℕ),
      P.canonical P k = LinearEquiv.refl K _ ∧ (P.canonical Q k).trans (Q.canonical R k) = P.canonical R k) ∧
  ∀ (m : ℕ) (K : Type) [CommRing K] [Algebra ℂ K] [Nontrivial K] [Algebra.FiniteType ℂ K]
    (A : Covering m K) [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra.FiniteType K (A.ring i)] (E : Layout A.cochains) (X : Type) [TopologicalSpace X]
    (D : Transport.Bundle E.base.Ambient X) (U : Set E.base.Ambient) (F : Family D U m) (H : A.Atlas E F) (k : ℕ),
    (∀ z : Cohomology A k, ∃ d, AlgebraicPairs.Bounded U (pairing H z) d) ∧
    ∀ (P : Generators A) (z : P.H k), pairing H (identify A P k z) = (P.atlas H).pairing z

theorem verified : Claims :=
  ⟨fun _ _ _ _ _ _ _ _ P f g h k => agree P f g h k,
    fun _ _ _ _ _ _ _ _ f _ h => closed f h,
    fun _ _ _ _ _ P Q R _ => ⟨P.canonical_self,P.canonical_comp Q R⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H _ => ⟨bounded H,independent H⟩⟩

end SharpPeriods.Homotopy