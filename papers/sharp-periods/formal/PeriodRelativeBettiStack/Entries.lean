module

public import PeriodRelativeBettiStack.Characters
public import PeriodRelativeBettiTravel.Pull
public import PeriodDiagramHomology.Continuations

@[expose] public section

/-!
# Specialization of a finite diagram of characters on pure-dimensional strata
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.DiagramStack

open scoped BigOperators

open CategoryTheory Set Schemes RelativeBetti AlgebraicGeometry
open AlgebraicBundleDiagram AlgebraicBundleSheet Hyperdescent
open scoped Schemes AffineRings
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite

namespace Entries

variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)

def Supports (U : Set (affine K).left) :=
  ∀ i, Geometric.Supports (DiagramCover.param S i) (𝟙 _) U

theorem selectable [Algebra.FiniteType ℂ K] [∀ i, Algebra.FiniteType ℂ (S.R i)] :
    Geometric.Selectable (Supports S) :=
  (Geometric.Selectable.many Finset.univ (fun i _ => Geometric.selectable (DiagramCover.param S i) (𝟙 _))).mono
    (fun _ h i => h i (Finset.mem_univ _))

variable {V : Type} [MetricSpace V] (f : V → Pt K) (j : G.Node)

def total : S.bundle.space f j ≃ₜ Strata.Pull (along (DiagramCover.param S j)) (specMap ∘ f) :=
  ((Homeomorph.refl V).prodCongr (affineHomeo (S.R j))).subtype
    (fun z => Fiber.equation S (f z.1) j z.2)

variable [ContractibleSpace V] (hf : Continuous f) {U : Set (affine K).left}
  (h : Supports S U) (hu : ∀ v, origin (specMap (f v)) ∈ U) (b : V) {t : Pt K} (ht : f b = t)
include hf h hu

theorem preserves : Descent.Preserves (S.bundle.land f b ht j) := by
  subst t
  let e := (Fiber.character S (f b) j).trans (Descent.fiber (along (DiagramCover.param S j)) (specMap ∘ f) b)
  let d := total S f j
  let H := (h j V ⟨_,continuous_spec.comp hf⟩ hu).some
  have hh := (Descent.homotopy d.symm.toHomotopyEquiv).comp
    ((Descent.total b H).comp (Descent.homotopy e.toHomotopyEquiv))
  have he : S.bundle.land f b rfl j = d.symm.toHomotopyEquiv.toFun.comp
      ((Cycles.Chains.incl _).comp e.toHomotopyEquiv.toFun) := by
    refine ContinuousMap.ext fun x => ?_
    change _ = d.symm (e x).val
    rw [← d.symm_apply_apply (S.bundle.land f b rfl j x)]
    rfl
  rwa [he]

theorem inclusion (k : ℕ) : Function.Bijective ((S.bundle.includeAt f (S.joint f) b ht).betti k) := by
  let L := S.bundle.includeAt f (S.joint f) b ht
  have hL := Pair.preserves L (S.bundle.land_embedding f b ht) (fun i => preserves S f i hf h hu b ht)
    (S.pull_cancel f) k
  let s := (S.bundle.fiber t).identify k
  let u := (S.bundle.pull f (S.joint f)).identify k
  have he : ⇑(L.betti k) = u ∘ L.classes k ∘ s.symm := by
    funext x
    obtain ⟨a,rfl⟩ := s.surjective x
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    exact L.betti_apply k a
  exact he.symm ▸ u.bijective.comp (hL.comp s.symm.bijective)

end Entries

end SharpPeriods.DiagramStack
