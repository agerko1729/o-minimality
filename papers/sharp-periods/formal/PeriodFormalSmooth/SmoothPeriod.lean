module

public import PeriodFormalSmooth.Poincare
public import PeriodFormalSmooth.Quasi
public import PeriodHomotopy

@[expose] public section

/-!
# Comparison with smooth ambient rings

A presentation by smooth ambient algebras,
with arbitrary ideals cutting out the pair,
computes the same cohomology as the canonical
polynomial diagram of the quotient.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open scoped Classical

namespace SharpPeriods.FormalSmooth

variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ} {A B : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra.FormallySmooth K (A.ring i)] (P : Generators A)

theorem columns : Columns P.π := by
  have h (i) := poincare (P.projection i) (A.ideal i) (P.surjective i)
  exact ⟨fun n i => (h i).1 n,fun i => (h i).2.zero,fun n i => (h i).2.positive n⟩

def restrict (k : ℕ) : P.H k ≃ₗ[K] A.cochains.Cohomology k :=
  LinearEquiv.ofBijective (P.π.induced k) ((columns P).bijective k)

variable [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]
    (f : Hom A B) (hf : f.Closed) (k : ℕ)

def identify : A.cochains.Cohomology k ≃ₗ[K] Homotopy.Cohomology B k :=
  (restrict (generators A) k).symm.trans ((generators A).equivalence (generators B) f hf k)

theorem projects (x : A.cochains.Cohomology k) :
    (generators B).π.induced k (identify f hf k x) = f.induced k x := by
  let e := restrict (generators A) k
  let y := e.symm x
  have he : (generators A).π.induced k y = x := e.apply_symm_apply x
  have hh := DFunLike.congr_fun ((generators A).natural (generators B) f (k := k)) y
  exact hh.trans (congrArg (f.induced k) he)

section Ambient

variable [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]
    [∀ i, Algebra.FormallySmooth K (B.ring i)]

include hf in
theorem quasi_isomorphism : Function.Bijective (f.induced k) := by
  let g := (identify f hf k).trans (restrict (generators B) k)
  have he : g.toLinearMap = f.induced k := LinearMap.ext (projects f hf k)
  rw [← he]
  exact g.bijective

end Ambient
section Periods

variable [Nontrivial K] [Algebra.FiniteType ℂ K]
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]
    {E : AffineRings.Layout B.cochains} {X : Type} [TopologicalSpace X] {D : Cycles.Transport.Bundle E.base.Ambient X}
    {U : Set E.base.Ambient} {F : Family D U m} (W : B.Atlas E F) (R : Frames A)

def ambient := (f.identical hf).atlas W R

theorem same (z : A.cochains.Cohomology k) :
    Homotopy.pairing W (identify f hf k z) = (ambient f hf W R).pairing z := by
  rw [← Homotopy.restriction,projects]
  exact f.same (ambient f hf W R) (Q := E.space) W ((f.identical hf).matches W R) z

end Periods
end SharpPeriods.FormalSmooth

end

/-!
## The diagram of singular coordinate algebras

Quotient each ambient ring by the ideal of
the locus. Restriction induces the usual
maps of the coordinate algebras.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.Cech SharpPeriods.Embeddings
open scoped Classical

namespace SharpPeriods.AlgebraicPairs.Covering

variable {K : Type} [CommRing K] {m : ℕ} (A : Covering m K) (i j : Index m)

abbrev coordinate := A.ring i ⧸ A.ideal i

abbrev projection := Ideal.Quotient.mkₐ K (A.ideal i)

def quotientMap (h : Le i j) : A.coordinate i →ₐ[K] A.coordinate j :=
  Ideal.quotientMapₐ (A.ideal j) (A.restrict i j h) (A.along i j h)

theorem proj_quotientMap (h : Le i j) : (A.quotientMap i j h).comp (A.projection i) = (A.projection j).comp (A.restrict i j h) :=
  AlgHom.ext fun _ => rfl

abbrev singular : Covering m K where
  ring := A.coordinate
  ideal _ := ⊥
  restrict := A.quotientMap
  id i := by
    apply Ideal.Quotient.algHom_ext K
    rw [show Ideal.Quotient.mkₐ K (A.ideal i) = A.projection i from rfl,proj_quotientMap,A.id]
    rfl
  comp i j l h k := by
    apply Ideal.Quotient.algHom_ext K
    rw [show Ideal.Quotient.mkₐ K (A.ideal i) = A.projection i from rfl,AlgHom.comp_assoc,proj_quotientMap,
      ← AlgHom.comp_assoc,proj_quotientMap,proj_quotientMap,AlgHom.comp_assoc,A.comp]
  along _ _ _ := bot_le

def quotient : Hom A A.singular := ⟨A.projection,A.proj_quotientMap,fun _ _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h⟩

theorem closed_quotient : A.quotient.Closed := by
  intro i
  refine ⟨Ideal.Quotient.mkₐ_surjective K (A.ideal i),?_⟩
  ext x
  exact Ideal.Quotient.eq_zero_iff_mem.symm

variable [Algebra ℂ K] [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra.FiniteType K (A.ring i)]

instance : ∀ i, Algebra.FiniteType K (A.singular.ring i) := fun i =>
  Algebra.FiniteType.of_surjective (A.projection i) (Ideal.Quotient.mkₐ_surjective K _)

def singularComparison [∀ i, Algebra.FormallySmooth K (A.ring i)] (k : ℕ) :
    A.cochains.Cohomology k ≃ₗ[K] Homotopy.Cohomology A.singular k :=
  FormalSmooth.identify A.quotient A.closed_quotient k

end SharpPeriods.AlgebraicPairs.Covering

end

/-!
## The intrinsic period of a singular pair

The smooth ambient presentation gives an
isomorphism with the algebraic cohomology
constructed from the singular coordinate
rings. Both give the same ordinary period.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings SharpPeriods.Cech SharpPeriods.AffineRings
open scoped Classical

namespace SharpPeriods.Embeddings.Hom

variable {K : Type} [CommRing K] [Algebra ℂ K] {m k : ℕ} {A B : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]
    {f : Hom A B} (h : f.Identical) {E : Layout A.cochains} (R : Frames B)
    {X : Type} [TopologicalSpace X] {D : Cycles.Transport.Bundle E.base.Ambient X}
    {U : Set E.base.Ambient} {F : Family D U m} (H : A.Atlas E F)

def Identical.change : B.Atlas (Embeddings.layout B E.base R) F where
  chart i := H.chart i ∘ f.point i
  embedding i := by
    rw [← funext (h.forward i)]
    exact (H.embedding i).comp (h.equiv i).isEmbedding
  image t ht i := by
    change (H.chart i ∘ f.point i) '' {x | E.base.store (B.basePoint i x) = t} = _
    rw [← H.image t ht i]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨f.point i y,(congrArg E.base.store (f.base i y)).trans hy,rfl⟩
    rintro ⟨y,hy,rfl⟩
    exact ⟨(h.equiv i).symm y,(congrArg E.base.store (h.base i y)).trans hy,congrArg _ (h.backward i y)⟩
  comm i j k x := by simp only [Function.comp_apply,f.arrow,H.comm]

end SharpPeriods.Embeddings.Hom

namespace SharpPeriods.AlgebraicPairs.Covering

variable {K : Type} [CommRing K] [Algebra ℂ K] {m k : ℕ} {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra.FiniteType K (A.ring i)] [Algebra.FiniteType ℂ K]
    {E : Layout A.cochains} {X : Type} [TopologicalSpace X]
    {D : Cycles.Transport.Bundle E.base.Ambient X} {U : Set E.base.Ambient} {F : Family D U m}
    (H : A.Atlas E F)

def Atlas.quotientFrames (A : Covering m K) [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra.FiniteType K (A.ring i)] : Frames A.singular := fun i => by
  have := Algebra.FiniteType.trans (R := ℂ) (S := K) (A := A.singular.ring i) inferInstance inferInstance
  exact affine _

def Atlas.singular : A.singular.Atlas (Embeddings.layout A.singular E.base (Atlas.quotientFrames A)) F :=
  (A.quotient.identical A.closed_quotient).change _ H

variable [Nontrivial K] [∀ i, Algebra.FormallySmooth K (A.ring i)]

theorem Atlas.singular_period (z : A.cochains.Cohomology k) :
    Homotopy.pairing H.singular (A.singularComparison k z) = H.pairing z := by
  rw [← Homotopy.restriction,singularComparison,FormalSmooth.projects]
  exact A.quotient.same (R := E.space) H H.singular (fun _ _ => rfl) z

end SharpPeriods.AlgebraicPairs.Covering