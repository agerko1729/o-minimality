module

public import PeriodFormalPair.Complex

@[expose] public section

/-!
# Geometric origin of relative Gauss–Manin modules
-/

namespace SharpPeriods.FormalPair

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Transport of exactness through the comparison isomorphisms
-/

section Copy

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

variable {K : Type} [Field K]
  {U V W X Y Z : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] (a : U ≃ₗ[K] X) (b : V ≃ₗ[K] Y) (c : W ≃ₗ[K] Z)
  {f : U →ₗ[K] V} {g : V →ₗ[K] W} {F : X →ₗ[K] Y} {G : Y →ₗ[K] Z}

theorem transfer (hf : ∀ x, b (f x) = F (a x)) (hg : ∀ y, c (g y) = G (b y))
    (h : g.ker = f.range) : G.ker = F.range := by
  ext y
  obtain ⟨v,rfl⟩ := b.surjective y
  rw [LinearMap.mem_ker,← hg,← map_zero c,c.injective.eq_iff,← LinearMap.mem_ker,h]
  constructor
  · rintro ⟨u,rfl⟩; exact ⟨_,(hf u).symm⟩
  rintro ⟨x,hx⟩
  obtain ⟨u,rfl⟩ := a.surjective x
  exact ⟨u,b.injective ((hf u).trans hx)⟩

end Copy

/-!
## The intrinsic maps in the long exact sequence
-/

section Intrinsic

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

variable {K : Type} [Field K] (A : Covering m K)

variable [Algebra ℂ K] [∀ i, Algebra.FiniteType K (A.ring i)] (k : ℕ)

abbrev X := Homotopy.Cohomology (absolute A) k

abbrev Y := Homotopy.Cohomology (closedPart A) k

abbrev H := Homotopy.Cohomology A k

abbrev poly := (generators A).ambient

def toPair := FormalSmooth.identify (generators A).π (generators A).closed k

def toAbsolute := absoluteEquiv (generators A).π (generators A).closed k

def toClosed := closedEquiv (generators A).π (generators A).closed k

def into : H A k →ₗ[K] X A k := Homotopy.functor (forget A) k

def out : X A k →ₗ[K] Y A k := Homotopy.functor (boundary A) k

def delta : Y A k →ₗ[K] H A (k+1) :=
  (toPair A (k+1)).toLinearMap.comp ((connecting (poly A) k).comp (toClosed A k).symm.toLinearMap)

theorem into_rule (x) : toAbsolute A k ((forget (poly A)).induced k x) = into A k (toPair A k x) :=
  restrict_natural _ _ _ _

theorem out_rule (x) : toClosed A k ((boundary (poly A)).induced k x) = out A k (toAbsolute A k x) :=
  boundary_natural _ _ _ _

theorem delta_rule (x) : toPair A (k+1) (connecting (poly A) k x) = delta A k (toClosed A k x) := by
  unfold delta
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

theorem injective : Function.Injective (into A 0) := by
  intro a b he
  obtain ⟨x,rfl⟩ := (toPair A 0).surjective a
  obtain ⟨y,rfl⟩ := (toPair A 0).surjective b
  rw [← into_rule,← into_rule] at he
  exact congrArg _ (initial _ ((toAbsolute A 0).injective he))

theorem exact_sequence : (out A k).ker = (into A k).range ∧ (delta A k).ker = (out A k).range ∧
    (into A (k+1)).ker = (delta A k).range :=
  ⟨transfer _ _ _ (into_rule A k) (out_rule A k) (exact_first (poly A) k),
   transfer _ _ _ (out_rule A k) (delta_rule A k) (exact_second (poly A) k),
   transfer _ _ _ (delta_rule A k) (into_rule A (k+1)) (exact_third (poly A) k)⟩

end Intrinsic

/-!
## Horizontality for all derivations of the base
-/

section Horizontal

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

variable {K : Type} [Field K] (A : Covering m K)

variable [Algebra ℂ K] [∀ i, Algebra.FiniteType K (A.ring i)] (k : ℕ)

variable (τ : Derivation ℂ K K)

theorem into_horizontal (x) : into A k ((FormalConnection.gauss A k).apply τ x) =
    (FormalConnection.gauss (absolute A) k).apply τ (into A k x) :=
  (FormalConnection.natural τ k _ _).symm

theorem out_horizontal (x) : out A k ((FormalConnection.gauss (absolute A) k).apply τ x) =
    (FormalConnection.gauss (closedPart A) k).apply τ (out A k x) :=
  (FormalConnection.natural τ k _ _).symm

theorem horizontal (z) : delta A k ((FormalConnection.gauss (closedPart A) k).apply τ z) =
    (FormalConnection.gauss A (k+1)).apply τ (delta A k z) := by
  let F := FormalConnection.vector (generators A) τ
  obtain ⟨x,rfl⟩ := (toClosed A k).surjective z
  have he : (FormalConnection.gauss (closedPart A) k).apply τ (toClosed A k x) =
      toClosed A k ((outer (inner F)).induced k x) :=
    (outer (inner F)).identifies _ _ x
  rw [he,← delta_rule,← delta_rule,intertwines F]
  exact (F.identifies _ _ _).symm

end Horizontal

/-!
## Geometric origin of relative Gauss–Manin modules
-/

section Origin

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

variable {K : Type} [Field K] [Algebra ℂ K] {n : ℕ} (Q : Coframe.Coordinates ℂ K (Fin n))
  (A : Covering m K) [∀ i, Algebra.FiniteType K (A.ring i)] (k : ℕ)

abbrev system := FormalComparison.intrinsic Q (FormalConnection.gauss A k)

def first : Mixed.Hom (system Q A k) (system Q (absolute A) k) :=
  ⟨into A k,fun i => into_horizontal A k (Q.component i)⟩

def second : Mixed.Hom (system Q (absolute A) k) (system Q (closedPart A) k) :=
  ⟨out A k,fun i => out_horizontal A k (Q.component i)⟩

def third : Mixed.Hom (system Q (closedPart A) k) (system Q A (k+1)) :=
  ⟨delta A k,fun i => horizontal A k (Q.component i)⟩

theorem degree_zero (h : Mixed.Origin (system Q (absolute A) 0)) : Mixed.Origin (system Q A 0) :=
  (first Q A 0).subspace (injective A) h

theorem origin (h : Mixed.Origin (system Q (absolute A) k)) (g : Mixed.Origin (system Q (closedPart A) (k-1))) :
    Mixed.Origin (system Q A k) := by
  cases k with
  | zero => exact degree_zero Q A h
  | succ k => exact .sequence ⟨third Q A k,first Q A (k+1),(exact_sequence A k).2.2.le⟩ g h

theorem origin_absolute (h : Mixed.Origin (system Q A k)) (g : Mixed.Origin (system Q (closedPart A) k)) :
    Mixed.Origin (system Q (absolute A) k) :=
  .sequence ⟨first Q A k,second Q A k,(exact_sequence A k).1.le⟩ h g

theorem origin_closed (h : Mixed.Origin (system Q (absolute A) k)) (g : Mixed.Origin (system Q A (k+1))) :
    Mixed.Origin (system Q (closedPart A) k) :=
  .sequence ⟨second Q A k,third Q A k,(exact_sequence A k).2.1.le⟩ h g

end Origin

end
end SharpPeriods.FormalPair
