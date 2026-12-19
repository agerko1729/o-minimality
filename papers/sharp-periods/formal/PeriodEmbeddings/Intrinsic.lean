module

public import PeriodEmbeddings.FiberMap
public import PeriodAlgebraicPairs.GraphBound
public import PeriodEmbeddings.LiftAtlas
public import PeriodEmbeddings.Envelope
public import PeriodAlgebraicPairs

@[expose] public section

/-!
# Naturality on ordinary singular homology

A comparison of ambient algebras compatible
with the charts transports the relative period
by pullback of its algebraic class.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Cycles.Chains CategoryTheory
open SharpPeriods.AlgebraicPairs SharpPeriods.Cech SharpPeriods.AffineRings
open scoped Classical

namespace SharpPeriods.Embeddings.Hom

variable {m k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] {A B : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]
    (f : Hom A B) {S : Affine K} {R : Frames A} {Q : Frames B}
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {D : Transport.Bundle S.Ambient X} {E : Transport.Bundle S.Ambient Y}
    {U V : Set S.Ambient} {F : Family D U m} {G : Family E V m}
    (P : A.Atlas (layout A S R) F) (W : B.Atlas (layout B S Q) G)
    {t : S.Ambient} (ht : t ∈ U) (hv : t ∈ V) (g : E.fiber t ⟶ D.fiber t)

theorem natural (h : (W.realize.fiber hv).Commutes (P.realize.fiber ht) (f.mapFiber S R Q t) g)
    (z : A.cochains.Cohomology k) (c : (Transport.singular k).obj (E.fiber t)) :
    (W.pairing (f.induced k z)).value t c = (P.pairing z).value t ((Transport.singular k).map g c) := by
  obtain ⟨x,rfl⟩ := (W.realize.equiv k hv).surjective c
  let T := (layout A S R).geometry A.constant A.cancel k
  let T' := (layout B S Q).geometry B.constant B.cancel k
  let M := (layout A S R).realize A.constant
  let M' := (layout B S Q).realize B.constant
  have hd := Compatible.cohomology (mem_univ t) (mem_univ t) T T' M M' Subset.rfl Subset.rfl
    (f.compatible S R Q t) z
  have hw := AlgebraicPairs.agrees W.realize T' M' Subset.rfl (subset_univ _) (f.induced k z) hv x
  have hp := AlgebraicPairs.agrees P.realize T M Subset.rfl (subset_univ _) z ht ((f.mapFiber S R Q t).classes k x)
  exact hw.trans ((congrFun hd x).trans (hp.symm.trans (congrArg ((P.pairing z).value t) (h.natural x).symm)))

variable (W' : B.Atlas (layout B S Q) F) (hc : ∀ i x, P.chart i (f.point i x) = W'.chart i x)

omit [Nontrivial K] in
include hc in
theorem compatible_id : (W'.realize.fiber ht).Commutes (P.realize.fiber ht) (f.mapFiber S R Q t) (𝟙 (D.fiber t)) := by
  intro i
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  exact ((congrArg (P.chart i) (f.read_fiber S R Q t i x)).trans (hc i _)).symm

include hc in
theorem same (z : A.cochains.Cohomology k) :
    W'.pairing (f.induced k z) = P.pairing z := by
  have he (t : S.Ambient) : (W'.pairing (f.induced k z)).value t = (P.pairing z).value t := by
    by_cases h : t ∈ U
    · refine LinearMap.ext fun c => ?_
      have hu := f.natural P W' h h _ (f.compatible_id P h W' hc) z c
      exact hu.trans (congrArg ((P.pairing z).value t) ((Transport.singular k).map_id_apply (D.fiber t) c))
    simp only [Covering.Atlas.pairing,ordinary,Values.ordinary,Values.ordinaryValue,values,h,dite_false]
    rfl
  exact congrArg (Pairing.mk D k) (funext he)

end SharpPeriods.Embeddings.Hom

end

noncomputable section

namespace SharpPeriods.Embeddings

variable {m : ℕ} {K : Type} [CommRing K] {A B : AlgebraicPairs.Covering m K}

theorem Hom.ext {f g : Hom A B} (h : f.map = g.map) : f = g := by
  cases f; cases g; cases h; rfl

end SharpPeriods.Embeddings

end

/-!
## Integration is independent of the polynomial embedding

The pairing associated to an ambient class is the
pairing of its restriction to the original diagram.
Changing generators leaves the pairing unchanged.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Cycles.Chains CategoryTheory
open SharpPeriods.AlgebraicPairs SharpPeriods.Cech SharpPeriods.AffineRings
open scoped Classical

namespace SharpPeriods.Embeddings.Generators

variable {m k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] [Algebra.FiniteType ℂ K]
    {A : Covering m K} [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    (P Q : Generators A) {E : Layout A.cochains} {X : Type} [TopologicalSpace X]
    {D : Transport.Bundle E.base.Ambient X} {U : Set E.base.Ambient} {F : Family D U m}
    (H : A.Atlas E F) (z : P.ambient.cochains.Cohomology k)

theorem restriction : H.pairing (P.π.induced k z) = (P.atlas H).pairing z :=
  P.π.same (P.atlas H) (Q := E.space) H (fun i => P.chart_at i H) z

omit [Algebra ℂ K] [Nontrivial K] [Algebra.FiniteType ℂ K]
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)] in
theorem change_π : Q.π.comp (P.change Q) = P.π := by
  have he : (Q.π.comp (P.change Q)).map = P.π.map :=
    funext fun i => AlgHom.ext fun p => P.change_eq i Q p
  exact Hom.ext he

theorem independent : (Q.atlas H).pairing ((P.change Q).induced k z) = (P.atlas H).pairing z := by
  rw [← restriction,← restriction,← LinearMap.comp_apply,← Hom.comp_induced,change_π]

theorem verified : Consequences (P.atlas H) := consequences (P.atlas H)

end SharpPeriods.Embeddings.Generators