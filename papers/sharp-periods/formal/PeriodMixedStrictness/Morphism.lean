module

public import PeriodMixedStrictness.Betti

@[expose] public section

/-!
# Strictness on relative Betti fibers for rational morphisms of mixed Hodge structures
-/

noncomputable section

open Set Function Module
open scoped Classical

namespace SharpPeriods.MixedStrictness

open CategoryTheory AlgebraicGeometry GeometricPeriods HodgeBundles
open Hodge.Decomposition RationalHodge
open scoped AlgebraicGeometry Schemes
variable {S S' : Schemes.Space} [Smooth S.hom] [Smooth S'.hom]
  {P : Pair S} {Q : Pair S'} {l : ℕ} {k : ℕ → ℤ}

/-- Two systems can have different Hodge index ranges in each weight. -/
structure System (P : Pair S) (l : ℕ) (k : ℕ → ℤ) where
  D : Image P
  depth : Fin l → ℕ
  B : Bifiltered D.F depth
  graded : Graded D.identify B
  rational : RationalData (MixedComparison.data graded)
  indexed : Indexed D B k

variable (H : System P l k) (J : System Q l k) (s : Schemes.Point S) (t : Schemes.Point S')
  (f : MixedComparison.V P s →ₗ[ℂ] MixedComparison.V Q t)

abbrev System.weight := W H.D H.B s
abbrev System.hodge := F H.D H.B s
abbrev System.opposed := realization H.D H.B H.graded s H.rational H.indexed

structure Filtered : Prop where
  rational : MapsTo f (P.lattice.carrier s) (fractions (Q.lattice.carrier t))
  weight : ∀ i, MapsTo f (H.weight s i) (J.weight t i)
  hodge : ∀ p, MapsTo f (H.hodge s p) (J.hodge t p)

structure Strict : Prop where
  weight : ∀ i, (H.weight s i).map f = J.weight t i ⊓ f.range
  hodge : ∀ p, (H.hodge s p).map f = J.hodge t p ⊓ f.range
  joint : ∀ p i, (H.hodge s p ⊓ H.weight s i).map f = J.hodge t p ⊓ J.weight t i ⊓ f.range

variable {H J s t f} (hf : Filtered H J s t f)
include hf

theorem morphism : Preserves (H.opposed s) (J.opposed t) f where
  W n hn := by
    let i : Fin (l+1) := ⟨n,by omega⟩
    change MapsTo f (steps H.D H.B s i.val) (steps J.D J.B t i.val)
    rw [steps_eq,steps_eq]
    exact hf.weight i
  F := hf.hodge
  G p a ha := by
    change conjugate (Q.lattice.full t) (f a) ∈ J.hodge t p
    rw [natural (P.lattice.full s) _ _ hf.rational]
    exact hf.hodge p ha

theorem strict : Strict H J s t f where
  weight i := by
    have e := weight (morphism hf) i.val (by omega)
    change (steps H.D H.B s i.val).map f = steps J.D J.B t i.val ⊓ f.range at e
    rwa [steps_eq,steps_eq] at e
  hodge := hodge (morphism hf)
  joint p i := by
    have e := joint (morphism hf) i.val (by omega) p
    change (H.hodge s p ⊓ steps H.D H.B s i.val).map f = J.hodge t p ⊓ steps J.D J.B t i.val ⊓ f.range at e
    rwa [steps_eq,steps_eq] at e

end SharpPeriods.MixedStrictness
