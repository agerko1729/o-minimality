module

public import PeriodPathHomology.Maps

@[expose] public section

/-!
# Restriction of path cohomology agrees with the Betti functor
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


variable {T} {U : TopPair.{0}} (f : T ⟶ U) {M : Type} [AddCommGroup M] [Module R M]
  {u : Arc U.right → M} (h : Cocycle U u)

theorem Cocycle.pull (h : Cocycle U u) : Cocycle T (u ∘ image f) := by
  refine ⟨h.closed.pull f.hom.right.hom,fun p => ?_⟩
  have e : image f (T.hom.hom.comp p)=U.hom.hom.comp (f.hom.left.hom.comp p) :=
    ContinuousMap.ext fun t => square f (p t)
  exact (congrArg u e).trans (h.relative _)

theorem natural (h : Cocycle U u) : (period U R h).comp (push R f)=period T R (h.pull f) := by
  have e : (integrate U R u).comp ((chains R f).f 1).hom = integrate T R (u ∘ image f) := by
    refine ext T R fun p => ?_
    change integrate U R u ((chains R f).f 1 (arc T R p))=_
    rw [map_arc,arc_eq U R u h.relative,arc_eq T R _ (h.pull f).relative]
    rfl
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := onto T R x
  let g := (HomologicalComplex.shortComplexFunctor _ _ 1).map (chains R f)
  let z : Cycles U R := Kronecker.mapped g v
  have r : push R f (cls T R v)=cls U R z := Kronecker.class_map g _
  change period U R h (push R f (cls T R v))=_
  exact (congrArg (period U R h) r).trans ((evaluate U R h z).trans
    ((LinearMap.congr_fun e v.val).trans (evaluate T R (h.pull f) v).symm))

theorem equal {u v : Arc T.right → M} (h : Cocycle T u) (g : Cocycle T v)
    (e : ∀ p,u p=v p) : period T R h=period T R g := by
  cases funext e
  rfl

theorem restriction {v : Arc U.right → ℂ} (p : Cocycle U v) :
    RelativeBetti.pull 1 f (period U ℂ p)=period T ℂ (p.pull f) := natural ℂ f p


end SharpPeriods.PathHomology
