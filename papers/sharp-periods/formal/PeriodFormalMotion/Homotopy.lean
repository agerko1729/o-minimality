module

public import PeriodFormalComparison.Pair

@[expose] public section

/-!
# Retractions up to algebraic homotopy
-/

namespace SharpPeriods.FormalMotion

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## A simultaneous choice of lifts for all moving morphisms
-/

section Lift

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} {A B : Covering m K}
  [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]
  (P : Generators A) (Q : Generators B)

def projection (i : Index m) := ((Q.projection i).restrictScalars ℂ).toLinearMap

def sectionMap (i : Index m) := ((projection Q i).exists_rightInverse_of_surjective
  (LinearMap.range_eq_top.mpr (Q.surjective i))).choose

theorem project (i : Index m) (x : B.ring i) : Q.projection i (sectionMap Q i x) = x :=
  DFunLike.congr_fun ((projection Q i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Q.surjective i))).choose_spec x

variable (f : Hom A B)

def anchor (i : Index m) (a : Fin (P.count i)) : Q.Ring i :=
  sectionMap Q i (f.map i (P.project i (MvPolynomial.X a)))

def label (i : Index m) (z : P.Vars i) : Q.Ring i :=
  Q.polynomial _ i z.1.2 (anchor P Q f _ z.2)

def eval (i : Index m) : P.Ring i →ₐ[K] Q.Ring i := MvPolynomial.aeval (label P Q f i)

theorem compatible (i j : Index m) (h : Le i j) :
    (Q.polynomial i j h).comp (eval P Q f i) = (eval P Q f j).comp (P.polynomial i j h) := by
  apply MvPolynomial.algHom_ext
  intro a
  have he : P.polynomial i j h (MvPolynomial.X a) = MvPolynomial.X (P.raise i j h a) := MvPolynomial.rename_X _ _
  simp only [AlgHom.comp_apply,eval,MvPolynomial.aeval_X,he]
  exact DFunLike.congr_fun (Q.comp a.1.val i j a.1.2 h) _

theorem evaluates (i : Index m) : (Q.projection i).comp (eval P Q f i) = (f.map i).comp (P.projection i) := by
  apply MvPolynomial.algHom_ext
  intro a
  have hp : P.projection i (MvPolynomial.X a) = P.label i a := MvPolynomial.aeval_X _ _
  simp only [AlgHom.comp_apply,eval,MvPolynomial.aeval_X,hp,label,Generators.label]
  have he := DFunLike.congr_fun (Q.comm _ i a.1.2) (anchor P Q f _ a.2)
  simp only [AlgHom.comp_apply,anchor,project] at he
  exact he.symm.trans (DFunLike.congr_fun (f.comm _ i a.1.2) _)

def lift : Hom P.ambient Q.ambient where
  map := eval P Q f
  comm := compatible P Q f
  along i x h := by
    change ((Q.projection i).comp (eval P Q f i)) x ∈ B.ideal i
    rw [evaluates]
    exact f.along i h

theorem realizes : Q.π.comp (lift P Q f) = f.comp P.π := Hom.ext (funext (evaluates P Q f))

end Lift

/-!
## Intrinsic homotopy invariance on arbitrary finite-type diagrams
-/

section Flow

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} {A B : Covering m K}
  [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]
  (P : Generators A) (Q : Generators B)

open SharpPeriods.Homotopy

variable (F : Flow A B)

theorem generator (i : Index m) (z : P.Vars i) :
    ∃ u, Curve (fun t => label P Q (F.point t) i z) u := by
  obtain ⟨u,hu⟩ := F.varies _ (P.project z.1.1 (MvPolynomial.X z.2))
  exact ⟨_,(hu.map (sectionMap Q z.1.1)).map ((Q.polynomial _ i z.1.2).restrictScalars ℂ).toLinearMap⟩

theorem moves (i : Index m) (x : P.Ring i) : ∃ u, Curve (fun t => eval P Q (F.point t) i x) u := by
  induction x using MvPolynomial.induction_on with
  | C a =>
    have he (t) : eval P Q (F.point t) i (MvPolynomial.C a) = algebraMap K (Q.Ring i) a :=
      (eval P Q _ _).commutes _
    simp only [he]
    exact ⟨_,Curve.const _⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨_,hp.choose_spec.add hq.choose_spec⟩
  | mul_X p j h =>
    have he (t) : eval P Q (F.point t) i (MvPolynomial.X j) = label P Q (F.point t) i j :=
      MvPolynomial.aeval_X _ _
    simp only [map_mul,he]
    exact ⟨_,h.choose_spec.bilinear (generator P Q F i j).choose_spec (LinearMap.mul ℂ _)⟩

def deformation : Flow P.ambient Q.ambient := ⟨fun t => lift P Q (F.point t),moves P Q F⟩

theorem action (k : ℕ) : P.action Q (F.point 1) k = P.action Q (F.point 0) k :=
  (P.of_lift Q _ _ (realizes P Q _)).symm.trans ((deformation P Q F).induced k |>.trans (P.of_lift Q _ _ (realizes P Q _)))

variable [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]

theorem invariant (k : ℕ) : functor (F.point 1) k = functor (F.point 0) k :=
  action (generators A) (generators B) F k

end Flow

/-!
## Retractions up to algebraic homotopy
-/

section Retract

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} {A B : Covering m K}
  [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]
  (P : Generators A) (Q : Generators B)

open SharpPeriods.Homotopy

variable (A B)

/-- The identities may hold modulo the ideals of the two pairs.
The other composition is allowed to be a deformation. -/
structure Retraction where
  inclusion : Hom A B
  retraction : Hom B A
  left : (retraction.comp inclusion).Agrees (Hom.id A)
  path : Flow B B
  first : (inclusion.comp retraction).Agrees (path.point 0)
  last : (path.point 1).Agrees (Hom.id B)

namespace Retraction

variable {A B} (r : Retraction A B) [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]
  (k : ℕ)

omit [∀ i, IsScalarTower ℂ K (B.ring i)] in
theorem left_inv : (functor r.retraction k).comp (functor r.inclusion k) = LinearMap.id := by
  let U := generators A
  let V := generators B
  exact ((U.action_comp V U _ _).symm.trans (U.action_agrees U _ r.left)).trans U.action_id

theorem right_inv : (functor r.inclusion k).comp (functor r.retraction k) = LinearMap.id := by
  let U := generators A
  let V := generators B
  refine ((V.action_comp U V _ _).symm.trans (V.action_agrees V _ r.first)).trans ?_
  exact ((invariant r.path k).symm.trans (V.action_agrees V _ r.last)).trans V.action_id

def equivalence : Cohomology A k ≃ₗ[K] Cohomology B k :=
  LinearEquiv.ofLinearMap (functor r.inclusion k) (functor r.retraction k) (r.right_inv k) (r.left_inv k)

theorem horizontal (τ : Derivation ℂ K K) (x) :
    r.equivalence k ((FormalConnection.gauss A k).apply τ x) = (FormalConnection.gauss B k).apply τ (r.equivalence k x) :=
  (FormalConnection.natural τ k r.inclusion x).symm

include r in
theorem origin {n : ℕ} (C : Coframe.Coordinates ℂ K (Fin n)) :
    Mixed.Origin (FormalComparison.intrinsic C (FormalConnection.gauss A k)) ↔
      Mixed.Origin (FormalComparison.intrinsic C (FormalConnection.gauss B k)) := by
  let T := FormalComparison.functor C r.inclusion k
  exact ⟨T.image (r.equivalence k).surjective,T.subspace (r.equivalence k).injective⟩

end Retraction

end Retract

end
end SharpPeriods.FormalMotion
