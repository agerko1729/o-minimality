module

public import PeriodEmbeddings.Intrinsic

@[expose] public section

/-!
# Periods via compatible smooth polynomial embeddings

Every system of algebra generators on the
intersections gives such embeddings. The
integration maps satisfy naturality under
change of generators.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles SharpPeriods.Cech SharpPeriods.AffineRings SharpPeriods.AlgebraicPairs

namespace SharpPeriods.Embeddings

def Claims : Prop :=
  (∀ (m : ℕ) (K : Type) [CommRing K] (A : Covering m K) [∀ i, Algebra.FiniteType K (A.ring i)],
    ∃ P : Generators A, P.π.Closed ∧ ∀ i, Algebra.Smooth K (P.ambient.ring i)) ∧
  (∀ (m : ℕ) (K : Type) [CommRing K] (A B C : Covering m K) (P : Generators A)
    (f : Hom A B) (g : Hom C B) (h : g.Closed),
    g.comp (P.lift f g h) = f.comp P.π) ∧
  ∀ (m : ℕ) (K : Type) [CommRing K] [Algebra ℂ K] [Nontrivial K] [Algebra.FiniteType ℂ K]
    (A : Covering m K) [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    (P Q : Generators A) (E : Layout A.cochains) (X : Type) [TopologicalSpace X]
    (D : Transport.Bundle E.base.Ambient X) (U : Set E.base.Ambient) (F : Family D U m) (H : A.Atlas E F),
    Consequences (P.atlas H) ∧
      ∀ k (z : P.ambient.cochains.Cohomology k),
        H.pairing (P.π.induced k z) = (P.atlas H).pairing z ∧
          (Q.atlas H).pairing ((P.change Q).induced k z) = (P.atlas H).pairing z

theorem verified : Claims :=
  ⟨fun _ _ _ A _ => ⟨generators A,(generators A).closed,(generators A).smooth⟩,
    fun _ _ _ _ _ _ P f g h => Hom.ext (funext fun i => P.section_π i f g h),
    fun _ _ _ _ _ _ _ _ _ P Q _ _ _ _ _ _ H =>
      ⟨P.verified H,fun _ z => ⟨P.restriction H z,P.independent Q H z⟩⟩⟩

end SharpPeriods.Embeddings