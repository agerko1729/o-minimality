module

public import PeriodBaseChange.Change
public import PeriodBaseChange.Intrinsic

@[expose] public section

/-!
# Compatibility of intrinsic classes with ordinary singular integration
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open scoped AffineRings
open AlgebraicPairs AffineRings Cech Cycles.Transport CategoryTheory

namespace Arrow

variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {u : K →ₐ[ℂ] L} {A : Covering m K} {B : Covering m L}
  [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
  [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ L (B.ring i)]
  (f : Arrow u A B)
  [Nontrivial K] [Nontrivial L] {k : ℕ} {E : Layout A.cochains} {F : Layout B.cochains}
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {D : Bundle E.base.Ambient X} {U : Set E.base.Ambient} {T : Family D U m}
  {G : Bundle F.base.Ambient Y} {V : Set F.base.Ambient} {S : Family G V m}
  (P : A.Atlas E T) (Q : B.Atlas F S) (s : Point L)
  (hu : E.base.store (s.comp u) ∈ U) (hv : F.base.store s ∈ V)
  (g : G.fiber (F.base.store s) ⟶ D.fiber (E.base.store (s.comp u)))

  [Algebra.FiniteType ℂ K] [Algebra.FiniteType ℂ L]
  [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType L (B.ring i)]

include hu hv in
theorem change_pairs (h : ∀ (i : Index m) (x : B.points i) (y : G.space (F.base.store s)),
    y.val = Q.chart i x → (Cycles.Chains.underlying g y).val = P.chart i (f.point i x))
    (z : Homotopy.Cohomology A k) (v : (singular k).obj (G.fiber (F.base.store s))) :
    (Homotopy.pairing P z).value _ ((singular k).map g v) =
      (Homotopy.pairing Q (f.change k z)).value _ v :=
  f.action_pairs P Q s hu hv g (Embeddings.generators A) (Embeddings.generators B)
    (f.commutes P Q s hu hv g h) z v

end Arrow
end SharpPeriods.RelativeBase
