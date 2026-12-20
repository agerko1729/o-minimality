module

public import PeriodRationalHodge

@[expose] public section

/-!
# Positive integral bilinear forms parallel for relative homology transport
-/

noncomputable section

open Set Function Module
open scoped Classical ComplexOrder

namespace SharpPeriods.FiniteHodge

open Hodge RationalHodge
variable {V T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup T] [Module ℂ T]
  {L : Set V} {M : Set T}

abbrev Bil (V : Type) [AddCommGroup V] [Module ℂ V] := V →ₗ[ℂ] Dual ℂ V

structure Positive (h : Full L) (B : Bil V) : Prop where
  symmetric : ∀ a b, B a b = B b a
  positive : ∀ a, a ≠ 0 → 0 < B a (conjugate h a)
  integral : ∀ a ∈ L, ∀ b ∈ L, B a b ∈ ZC

open CategoryTheory AlgebraicGeometry GeometricPeriods
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

abbrev Move {s t : Schemes.Point S} (γ : Path s t) := RationalHodge.fiber P γ 1 γ.target

structure Form where
  B : ∀ x, Bil (MixedComparison.V P x)
  good : ∀ x, Positive (P.lattice.full x) (B x)
  flat : ∀ {s t} (γ : Path s t) a b, B t (Move P γ a) (Move P γ b) = B s a b

def FiniteMonodromy := ∀ s, (range (fun γ : Path s s => Move P γ)).Finite

end SharpPeriods.FiniteHodge
