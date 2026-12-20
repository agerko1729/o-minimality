module

public import PeriodPathHomology.Naturality

@[expose] public section

/-!
# Integral generators, evaluation and naturality for relative singular paths
-/

noncomputable section

namespace SharpPeriods.PathHomology

open Set Function CategoryTheory Opposite Convexity unitInterval
open Cycles.Transport (singularPair singularPairs)
open Cycles.Chains (Delta Simp)
open PathCocycles (Arc side param time)
open RelativeBetti
open scoped Simplicial
set_option autoImplicit false

variable (T : TopPair.{0}) (R : Type) [CommRing R]


structure Claims : Prop where
  generation : ∀ (T : TopPair.{0}) (R : Type) [CommRing R] {J : Type} (a : J → Arc T.right)
    (h : ∀ j,Returns T (a j)),Detects T a → Submodule.span R (range fun i => path T R (a i) (h i))=⊤
  evaluation : ∀ (T : TopPair.{0}) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    {u : Arc T.right → M} (h : Cocycle T u) (a : Arc T.right) (t : Returns T a),
    period T R h (path T R a t)=u a
  coefficient : ∀ (T : TopPair.{0}) (a : Arc T.right) (t : Returns T a),
    inc T 1 (path T ℤ a t)=path T ℂ a t
  natural : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] {T U : TopPair.{0}}
    (f : T ⟶ U) {u : Arc U.right → M} (h : Cocycle U u),
    (period U R h).comp (push R f)=period T R (h.pull f)

theorem verified : Claims :=
  ⟨@generate,fun T R _ _ _ _ _ h => value T R h,integer,fun R _ _ _ _ _ _ f _ h => natural R f h⟩


end SharpPeriods.PathHomology
