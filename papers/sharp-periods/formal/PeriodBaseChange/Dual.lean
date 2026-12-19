module

public import PeriodBaseChange.Fiber
public import PeriodAlgebraicPairs.GraphBound

@[expose] public section

/-!
# Algebraic pullback and pushforward in relative Betti homology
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

omit [Nontrivial K] [Nontrivial L] in
theorem commutes (h : ∀ (i : Index m) (x : B.points i) (y : G.space (F.base.store s)),
    y.val = Q.chart i x → (Cycles.Chains.underlying g y).val = P.chart i (f.point i x)) :
    (Q.realize.fiber hv).Commutes (P.realize.fiber hu) (f.mapFiber E F s) g := by
  intro i
  refine ContinuousMap.ext (fun x => Subtype.ext ?_)
  change (Cycles.Chains.underlying g ((Q.realize.fiber hv).map i x)).val =
    P.chart i (A.readPoint E i _ (f.fiberMap E F s i x))
  rw [f.read_fiber]
  exact h _ _ _ rfl

/-- Pullback on completed algebraic cohomology is dual to
the induced map on ordinary relative singular homology. -/
theorem pairs (h : (Q.realize.fiber hv).Commutes (P.realize.fiber hu) (f.mapFiber E F s) g)
    (z : A.cochains.Cohomology k) (v : (singular k).obj (G.fiber (F.base.store s))) :
    (P.pairing z).value _ ((singular k).map g v) = (Q.pairing (f.induced k z)).value _ v := by
  obtain ⟨w,rfl⟩ := (Q.realize.equiv k hv).surjective v
  have he := h.natural w
  change (singular k).map g (Q.realize.equiv k hv w) = P.realize.equiv k hu ((f.mapFiber E F s).classes k w) at he
  rw [he]
  refine (AlgebraicPairs.agrees P.realize (E.geometry A.constant A.cancel k)
    (E.realize A.constant) Subset.rfl (subset_univ _) z hu _).trans ?_
  refine Eq.trans ?_ (AlgebraicPairs.agrees Q.realize (F.geometry B.constant B.cancel k)
    (F.realize B.constant) Subset.rfl (subset_univ _) _ hv w).symm
  have ha := Compatible.cohomology (f := f) (mem_univ _) (mem_univ _)
    (E.geometry A.constant A.cancel k) (F.geometry B.constant B.cancel k) (E.realize A.constant)
    (F.realize B.constant) Subset.rfl Subset.rfl (f.compatible E F s) z
  exact (congrFun ha w).symm

end Arrow
end SharpPeriods.RelativeBase
