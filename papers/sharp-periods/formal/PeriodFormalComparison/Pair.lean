module

public import PeriodFormalComparison.Cover
public import PeriodFormalComparison.Graded

@[expose] public section

/-!
# Comparison with a smooth quotient
-/

namespace SharpPeriods.FormalComparison

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Smooth test isomorphisms require no extra smoothness assumptions
-/

section Automatic

open Cartan Hartshorne.Algebras
open scoped Classical

namespace Probe

variable {J K : Type} [Fintype J] [Field K] [Algebra ℂ K] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {m n : ℕ} {A : AlgebraicPairs.Covering m K}
  {S : Spread.Family K B R} (P : Probe A S) (Q : Coframe.Coordinates ℂ K (Fin n))
  [∀ i, Algebra.FiniteType K (A.ring i)]

variable (h : ∀ j, Function.Bijective (P.map j))

omit [Algebra ℂ K] [∀ i, Algebra.FiniteType K (A.ring i)] in
include h in
theorem formallySmooth (i : Cech.Index m) : Algebra.FormallySmooth K (A.ring i) := by
  obtain ⟨j,rfl⟩ := P.e.surjective i
  let : Algebra.FormallySmooth K (R j) := Affine.smooth (S.patch j)
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective (P.map j) (h j)).symm

include h in
theorem columns : FormalSmooth.Columns (Embeddings.generators A).π := by
  let (i : Cech.Index m) : Algebra ℂ (A.ring i) := Algebra.compHom _ (algebraMap ℂ K)
  let (i : Cech.Index m) : IsScalarTower ℂ K (A.ring i) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let (i : Cech.Index m) : Algebra.FormallySmooth K (A.ring i) := P.formallySmooth h i
  exact FormalSmooth.columns _

def equivalence (k : ℕ) : Homotopy.Cohomology A k ≃ₗ[K] P.part Q k :=
  (LinearEquiv.ofInjective _ (P.injective_of_columns Q k h (P.columns h))).trans
    (LinearEquiv.ofEq _ _ (P.range_of_columns Q k h (P.columns h)))

theorem intertwine (k : ℕ) (v) (i : Fin n) :
    (P.equivalence Q h k ((FormalConnection.gauss A k).apply (Q.component i) v)).val =
      (S.connection Q.commuting).op i (P.equivalence Q h k v).val := (P.morph Q k).rule i v

include h in
theorem automatic (k : ℕ) (hg : Mixed.Origin (S.connection Q.commuting)) :
    Mixed.Origin (intrinsic Q (FormalConnection.gauss A k)) :=
  P.origin Q k hg (P.injective_of_columns Q k h (P.columns h))

end Probe

end Automatic

/-!
## Preservation by quotients and changes of ambient diagram
-/

section Quotient

open AlgebraicPairs
open scoped Classical

variable {m n : ℕ} {K : Type} [Field K] [Algebra ℂ K] (Q : Coframe.Coordinates ℂ K (Fin n))
  {A E : Covering m K} [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (E.ring i)]
  (f : Embeddings.Hom A E) (k : ℕ)

def functor : Mixed.Hom (intrinsic Q (FormalConnection.gauss A k)) (intrinsic Q (FormalConnection.gauss E k)) where
  map := Homotopy.functor f k
  rule i x := (FormalConnection.natural (Q.component i) k f x).symm

def change (h : f.Closed) : Homotopy.Cohomology A k ≃ₗ[K] Homotopy.Cohomology E k :=
  (Embeddings.generators A).equivalence (Embeddings.generators E) f h k

theorem quotient (h : f.Closed) :
    Mixed.Origin (intrinsic Q (FormalConnection.gauss A k)) ↔ Mixed.Origin (intrinsic Q (FormalConnection.gauss E k)) := by
  let g := functor Q f k
  let e := change f k h
  exact ⟨g.image e.surjective,g.subspace e.injective⟩

namespace Pair

variable {R : Vertex m → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
  (T : Filtered.Embedded (K := K) Filtered.arrow R) (P : Coframe.Coordinates ℂ K (Fin n))

theorem origin (d : ℕ) : Mixed.Origin (intrinsic P (FormalConnection.gauss (cover T) d)) :=
  (probe T).automatic P (bijective T) d (T.origin P.commuting)

theorem presented (g : Embeddings.Hom A (cover T)) (h : g.Closed) (d : ℕ) :
    Mixed.Origin (intrinsic P (FormalConnection.gauss A d)) :=
  (quotient P g d h).mpr (origin T P d)

theorem reduced (g : Embeddings.Hom (cover T) A) (h : g.Closed) (d : ℕ) :
    Mixed.Origin (intrinsic P (FormalConnection.gauss A d)) :=
  (quotient P g d h).mp (origin T P d)

theorem of_probe (V : Probe A (diagram T)) (h : ∀ j, Function.Bijective (V.map j)) (d : ℕ) :
    Mixed.Origin (intrinsic P (FormalConnection.gauss A d)) :=
  V.automatic P h d (T.origin P.commuting)

end Pair

end Quotient

/-!
## Functoriality of the comparison maps
-/

section Naturality

open Cartan Hartshorne.Algebras
open scoped Classical

namespace Probe

variable {J K H : Type} [Fintype J] [Fintype H] [Field K] [Algebra ℂ K] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {m : ℕ} {A : AlgebraicPairs.Covering m K}
  {S : Spread.Family K B R} (P : Probe A S) (Q : Coframe.Coordinates ℂ K H)
  (F : ∀ b, FormalConnection.Vector (Q.component b) A)

variable {L : AlgebraicPairs.Covering m K} (f : Embeddings.Hom L A)
  (G : ∀ b, FormalConnection.Vector (Q.component b) L)

omit [Fintype H] in
theorem relative_comp (x : L.cochains.Cochain) : P.base Q F (f.total x) = (P.comp f).base Q G x := by
  refine ext_layer (K := K) fun n => funext fun j => ?_
  rw [at_base,at_base]
  let v := x n (P.e j)
  let a := DeRham.Adic.approx _ 1 v
  have ha : DeRham.Adic.Lifts _ 1 v a := DeRham.Adic.lifts _ 1 v
  have hp := DeRham.pull_lift (f.map _) (f.along (P.e j)) ha
  refine (P.component Q F j n _ _ hp).trans (Eq.trans ?_ ((P.comp f).component Q G j n _ a ha).symm)
  exact congrArg (fun z => P.toLabels.phase j n • (Coframe.relative _ (P.ordinary j)).encode n z)
    (DeRham.pull_comp (f.map (P.e j)) n (P.map j) a).symm

theorem induced_comp (k : ℕ) : (P.induced Q F k).comp (f.induced k) = (P.comp f).induced Q G k := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y,rfl⟩ := L.cochains.surj k x
  rw [LinearMap.comp_apply,Embeddings.Hom.induced_class,induced_class,induced_class]
  exact congrArg _ (P.relative_comp Q F f G y.1)

variable {A' : AlgebraicPairs.Covering m K}

omit [Algebra ℂ K] in
theorem comp_assoc (g : Embeddings.Hom A' L) : (P.comp f).comp g = P.comp (f.comp g) := rfl

variable {n : ℕ} (U : Coframe.Coordinates ℂ K (Fin n)) [∀ i, Algebra.FiniteType K (A.ring i)]
  [∀ i, Algebra.FiniteType K (L.ring i)]

theorem morph_comp (k : ℕ) :
    (P.morph U k).map.comp (Homotopy.functor f k) = ((P.comp f).morph U k).map := by
  let M := Embeddings.generators L
  let N := Embeddings.generators A
  have he : P.ambient.comp (M.lifted N f) = (P.comp f).ambient := by
    unfold ambient
    rw [comp_assoc,comp_assoc,M.realizes]
  change (P.ambient.induced U (lifts (A := A) U) k).comp ((M.lifted N f).induced k) =
    (P.comp f).ambient.induced U (lifts (A := L) U) k
  rw [P.ambient.induced_comp U _ (M.lifted N f) (lifts (A := L) U),he]

end Probe

end Naturality

/-!
## Comparison with a smooth quotient
-/

section Compare

open Cartan Hartshorne.Algebras
open scoped Classical

namespace Probe

variable {J K : Type} [Fintype J] [Field K] [Algebra ℂ K] {B : Cartan.Index J}
  {R : J → Type} [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {m n : ℕ} {A : AlgebraicPairs.Covering m K}
  {S : Spread.Family K B R} (P : Probe A S) (Q : Coframe.Coordinates ℂ K (Fin n))
  [∀ i, Algebra.FiniteType K (A.ring i)]

variable {E : AlgebraicPairs.Covering m K} [∀ i, Algebra.FiniteType K (E.ring i)]
  (h : ∀ j, Function.Bijective (P.map j)) (f : Embeddings.Hom E A) (g : f.Closed) (k : ℕ)

def comparison : Homotopy.Cohomology E k ≃ₗ[K] (P.comp f).part Q k :=
  (change f k g).trans (P.equivalence Q h k)

theorem comparison_apply (z) :
    (P.comparison Q h f g k z).val = ((P.comp f).morph Q k).map z :=
  DFunLike.congr_fun (P.morph_comp f Q k) z

theorem comparison_horizontal (v) (i : Fin n) :
    (P.comparison Q h f g k ((FormalConnection.gauss E k).apply (Q.component i) v)).val =
      (S.connection Q.commuting).op i (P.comparison Q h f g k v).val := by
  rw [comparison_apply,comparison_apply]
  exact ((P.comp f).morph Q k).rule i v

include h g in
theorem quotient_origin (hg : Mixed.Origin (S.connection Q.commuting)) :
    Mixed.Origin (intrinsic Q (FormalConnection.gauss E k)) :=
  (quotient Q f k g).mpr (P.automatic Q h k hg)

end Probe

end Compare

end
end SharpPeriods.FormalComparison
