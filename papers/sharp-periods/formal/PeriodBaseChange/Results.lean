module

public import PeriodBaseChange.Pairing

@[expose] public section

/-!
# Intrinsic algebraic cohomology and Betti pairing under change of base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open Cech AlgebraicPairs

def ActionClaims : Prop :=
  ∀ (m k : ℕ) (K L M : Type) [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [CommRing M] [Algebra ℂ M] (u : K →ₐ[ℂ] L) (v : L →ₐ[ℂ] M)
    (A : Covering m K) (B : Covering m L) (C : Covering m M)
    [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType L (B.ring i)]
    [∀ i, Algebra.FiniteType M (C.ring i)] (f : Arrow u A B) (g : Arrow v B C)
    (z : Homotopy.Cohomology A k),
    (Arrow.identity A).change k z = z ∧ (g.compose f).change k z = g.change k (f.change k z) ∧
      ∀ h, f.Agrees h → f.change k = h.change k

theorem action_verified : ActionClaims := by
  intro m k K L M _ _ _ _ _ _ u v A B C _ _ _ f g z
  exact ⟨Arrow.change_id k z,f.change_comp g k z,fun h he => f.change_agrees k h he⟩

open AffineRings Cycles.Transport CategoryTheory
open scoped AffineRings

def PairingClaims : Prop :=
  ∀ (m k : ℕ) (K L : Type) [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Nontrivial K] [Nontrivial L] [Algebra.FiniteType ℂ K] [Algebra.FiniteType ℂ L]
    (u : K →ₐ[ℂ] L) (A : Covering m K) (B : Covering m L)
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ L (B.ring i)]
    [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType L (B.ring i)]
    (f : Arrow u A B) (E : Layout A.cochains) (F : Layout B.cochains)
    (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (D : Bundle E.base.Ambient X) (U : Set E.base.Ambient) (T : Family D U m)
    (G : Bundle F.base.Ambient Y) (V : Set F.base.Ambient) (S : Family G V m)
    (P : A.Atlas E T) (Q : B.Atlas F S) (s : Point L)
    (_ : E.base.store (s.comp u) ∈ U) (_ : F.base.store s ∈ V)
    (g : G.fiber (F.base.store s) ⟶ D.fiber (E.base.store (s.comp u))),
    (∀ (i : Index m) (x : B.points i) (y : G.space (F.base.store s)),
      y.val = Q.chart i x → (Cycles.Chains.underlying g y).val = P.chart i (f.point i x)) →
    ∀ (z : Homotopy.Cohomology A k) (v : (singular k).obj (G.fiber (F.base.store s))),
      (Homotopy.pairing P z).value _ ((singular k).map g v) =
        (Homotopy.pairing Q (f.change k z)).value _ v

theorem pairing_verified : PairingClaims := by
  intro m k K L _ _ _ _ _ _ _ _ u A B _ _ _ _ _ _ f E F X Y _ _ D U T G V S P Q s hu hv g h z v
  exact f.change_pairs P Q s hu hv g h z v

def Claims := ActionClaims ∧ PairingClaims

theorem verified : Claims := ⟨action_verified,pairing_verified⟩
end SharpPeriods.RelativeBase
