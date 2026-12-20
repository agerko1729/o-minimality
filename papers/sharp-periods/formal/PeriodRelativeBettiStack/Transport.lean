module

public import PeriodRelativeBettiStack.Family
public import PeriodRelativeBettiStack.Entries
public import PeriodAlgebraicBundleTransport.Locus
public import PeriodRelativeBettiPerverse.Dimension

@[expose] public section

/-!
# Transport through a simultaneous smooth affine resolution
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.DiagramStack

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Schemes AlgebraicBundleDiagram AlgebraicBundleSheet
open Hyperdescent Hyperdescent.Stack
open scoped Schemes AffineRings
variable {G : Diagram.Shape} {K : Type} [CommRing K] [Algebra ℂ K] {S : Rings K G}
  [∀ i, Algebra.FiniteType ℂ (S.R i)] {N : ℕ} {M : DiagramCover.Resolution S N} (A : Layout S M)
open AlgebraicBundleTransport RelativeBetti
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite

variable {x y : Pt K} (γ : Path x y) {k : ℕ}

omit [∀ i, Algebra.FiniteType ℂ (S.R i)] in
theorem related (a : Cycle S k x) (b : Cycle S k y) :
    Related S γ k a b ↔ (S.bundle.includeAt γ (S.joint γ) 0 γ.source).betti k a =
      (S.bundle.includeAt γ (S.joint γ) 1 γ.target).betti k b := by
  obtain ⟨v,rfl⟩ := ((S.bundle.fiber x).identify k).surjective a
  obtain ⟨w,rfl⟩ := ((S.bundle.fiber y).identify k).surjective b
  rw [Diagram.System.Morphism.betti_apply,Diagram.System.Morphism.betti_apply,Equiv.apply_eq_iff_eq]
  unfold Related
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact ⟨fun e => e.choose_spec,fun e => ⟨S.joint γ,e⟩⟩

namespace Layout

variable [Algebra.FiniteType ℂ K] (hk : k+2 ≤ N) (a : Cycle A.rings k x) (b : Cycle A.rings k y)

/-- Transport in the smooth resolution always projects to
transport in the initial diagram. -/
theorem forward (h : Related A.rings γ k a b) : Related S γ k (A.linear hk x a) (A.linear hk y b) := by
  apply (related γ _ _).mpr
  exact (A.square γ hk 0 γ.source a).symm.trans
    ((congrArg ((A.aligned γ).lin k) ((related γ _ _).mp h)).trans (A.square γ hk 1 γ.target b))

def Supports (U : Set (affine K).left) := Entries.Supports S U ∧ Entries.Supports A.rings U

theorem selectable : Geometric.Selectable A.Supports := by
  let _ : ∀ i, Algebra.FiniteType ℂ (A.rings.R i) := fun _ => inferInstance
  exact (Entries.selectable S).both (Entries.selectable A.rings)

theorem transports {U : Set (affine K).left} (h : A.Supports U)
    (hv : ∀ t, Schemes.origin (specMap (γ t)) ∈ U) :
    Related A.rings γ k a b ↔ Related S γ k (A.linear hk x a) (A.linear hk y b) := by
  let _ := Local.interval
  have hu := Entries.inclusion S γ γ.continuous h.1 hv 0 γ.source k
  have hl := Entries.inclusion A.rings γ γ.continuous h.2 hv 0 γ.source k
  have inj := (A.aligned γ).injective (A.computes hk x)
    (A.rings.bundle.includeAt γ (A.rings.joint γ) 0 γ.source)
    (S.bundle.includeAt γ (S.joint γ) 0 γ.source) (fun _ _ => rfl) hl.2 hu.1
  refine ⟨A.forward γ hk a b,fun t => (related γ a b).mpr (inj ?_)⟩
  exact (A.square γ hk 0 γ.source a).trans (((related γ _ _).mp t).trans (A.square γ hk 1 γ.target b).symm)

def Works (U : Set (affine K).left) :=
  ∀ (k : ℕ) (hk : k+2 ≤ N) (x y : Pt K) (γ : Path x y), (∀ t, Schemes.origin (specMap (γ t)) ∈ U) →
    ∀ a b, Related A.rings γ k a b ↔ Related S γ k (A.linear hk x a) (A.linear hk y b)

theorem works {U : Set (affine K).left} (h : A.Supports U) : A.Works U :=
  fun _ hk _ _ γ hv a b => A.transports γ hk a b h hv

/-- A single pure-dimensional frontier partition works in all
degrees within the truncation range. -/
theorem strata : ∃ D : Geometric.Partition (affine K) univ,
    ∀ T ∈ D.pieces, Perverse.Pure T ∧ A.Works T.support := by
  obtain ⟨D,hD⟩ := Perverse.partition ⊤ A.selectable
  exact ⟨D,fun T ht => ⟨(hD T ht).1,A.works (hD T ht).2⟩⟩

theorem generic [IsDomain K] :
    ∃ q : K, q ≠ 0 ∧ ∀ (k : ℕ) (hk : k+2 ≤ N) (x y : Pt K) (γ : Path x y),
      (∀ t, γ t q ≠ 0) → ∀ a b, Related A.rings γ k a b ↔ Related S γ k (A.linear hk x a) (A.linear hk y b) := by
  obtain ⟨U,hU,⟨z,hz,_⟩,he⟩ := A.selectable univ ⟨(⟨⊥,inferInstance⟩ : PrimeSpectrum K),mem_univ _⟩
  obtain ⟨_,⟨q,rfl⟩,hz',h⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens (R := K)).exists_subset_of_mem_open hz hU
  have hu := A.works (he (Pair.principal q) (fun _ hi => ⟨h hi,mem_univ _⟩))
  refine ⟨q,?_,fun k hk x y γ hv => hu k hk x y γ (fun i => (Pair.principal_iff (γ i) q).mpr (hv i))⟩
  intro hq
  subst q
  exact ((PrimeSpectrum.mem_basicOpen (0 : K) z).mp hz') (Ideal.zero_mem _)

end Layout

end SharpPeriods.DiagramStack
