module

public import PeriodFormalPair.Intrinsic
public import PeriodFormalUnion.Consequences

@[expose] public section

/-!
# Five-lemma comparison for a map of pairs
-/

namespace SharpPeriods.FormalPair

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Naturality with respect to maps of algebraic pairs
-/

section Natural

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

variable {K : Type} [Field K] (A : Covering m K)

variable [Algebra ℂ K] {A} {B : Covering m K} (f : Hom A B) (k : ℕ)

def morphism : (square A).Morphism (square B) where
  first := f
  left := absoluteMap f
  right := repeatMap f
  last := partMap f
  a := (restrict_eq f).symm
  b := Hom.ext (funext fun i => f.comm i (upper i) (up i))
  c := (boundary_eq f).symm
  d := (restrict_eq (repeatMap f)).symm

theorem commutation (x) :
    connecting B k ((partMap f).induced k x) = f.induced (k+1) (connecting A k x) :=
  (morphism f).natural k x

omit [Algebra ℂ K] in
theorem agrees_of_eq {f g : Hom A B} (h : f=g) : f.Agrees g := by subst g; exact fun _ _ => by simp

variable [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]


omit [Algebra ℂ K] [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)] in
theorem part_comp {C : Covering m K} (f : Hom A B) (g : Hom B C) :
    (partMap g).comp (partMap f) = partMap (g.comp f) := Hom.ext rfl

def lift := (generators A).lifted (generators B) f

theorem natural_pair (x : (poly A).cochains.Cohomology k) :
    toPair B k ((lift f).induced k x) = Homotopy.functor f k (toPair A k x) :=
  FormalSmooth.natural (generators A).π (generators A).closed (generators B).π (generators B).closed
    f (lift f) (agrees_of_eq ((generators A).realizes (generators B) f)) x

theorem natural_closed (x : (closedPart (poly A)).cochains.Cohomology k) :
    toClosed B k ((partMap (lift f)).induced k x) = Homotopy.functor (partMap f) k (toClosed A k x) := by
  have hg : (partMap (generators B).π).comp (partMap (lift f)) = (partMap f).comp (partMap (generators A).π) := by
    rw [part_comp,part_comp,lift,Generators.realizes]
  exact FormalSmooth.natural _ (part_closed _ (generators A).closed) _ (part_closed _ (generators B).closed)
    (partMap f) (partMap (lift f)) (agrees_of_eq hg) x

theorem natural (z : Y A k) :
    delta B k (Homotopy.functor (partMap f) k z) = Homotopy.functor f (k+1) (delta A k z) := by
  obtain ⟨x,rfl⟩ := (toClosed A k).surjective z
  rw [← natural_closed f,← delta_rule,← delta_rule,commutation (lift f),natural_pair]

end Natural

/-!
## Comparison of relative cohomology from the two absolute comparisons
-/

section Compare

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

variable {l : ℕ} {K : Type} [Field K] [Algebra ℂ K] {A : Covering m K} {B : Covering l K}
  [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]

/-- A compatible map of the three sequences. The two sides may use
different numbers of charts. -/
structure Comparison (A : Covering m K) (B : Covering l K)
    [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)] where
  pair : ∀ k, H A k →ₗ[K] H B k
  ambient : ∀ k, X A k →ₗ[K] X B k
  closed : ∀ k, Y A k →ₗ[K] Y B k
  first : ∀ k x, into B k (pair k x) = ambient k (into A k x)
  second : ∀ k x, out B k (ambient k x) = closed k (out A k x)
  third : ∀ k x, delta B k (closed k x) = pair (k+1) (delta A k x)

namespace Comparison

variable (T : Comparison A B) (k : ℕ)

theorem mono (h : Function.Injective (T.ambient k)) (g : Function.Surjective (T.ambient (k-1)))
    (f : Function.Injective (T.closed (k-1))) : Function.Injective (T.pair k) := by
  refine LinearMap.ker_eq_bot.mp (le_antisymm (fun x hx => ?_) bot_le)
  change T.pair k x = 0 at hx
  have hz : into A k x = 0 := h (by rw [← T.first,hx,map_zero,map_zero])
  change x = 0
  cases k with
  | zero => exact injective A (hz.trans (map_zero _).symm)
  | succ k =>
    obtain ⟨y,rfl⟩ := (exact_sequence A k).2.2.le hz
    rw [← T.third] at hx
    obtain ⟨z,he⟩ := (exact_sequence B k).2.1.le hx
    obtain ⟨w,rfl⟩ := g z
    have hv : out A k w = y := f ((T.second k w).symm.trans he)
    exact (exact_sequence A k).2.1.ge ⟨w,hv⟩

theorem epi (h : Function.Surjective (T.ambient k)) (g : Function.Injective (T.closed k))
    (f : Function.Surjective (T.closed (k-1))) : Function.Surjective (T.pair k) := by
  intro x
  obtain ⟨y,hy⟩ := h (into B k x)
  have hp : out B k (into B k x) = 0 := (exact_sequence B k).1.ge ⟨x,rfl⟩
  have hc : out A k y = 0 := g (by rw [← T.second,hy,hp,map_zero])
  obtain ⟨z,rfl⟩ := (exact_sequence A k).1.le hc
  have he := (T.first k z).trans hy
  cases k with
  | zero => exact ⟨z,injective B he⟩
  | succ k =>
    have hk : into B (k+1) (x - T.pair (k+1) z) = 0 := by rw [map_sub,he,sub_self]
    obtain ⟨w,hw⟩ := (exact_sequence B k).2.2.le hk
    change Function.Surjective (T.closed k) at f
    obtain ⟨v,rfl⟩ := f w
    exact ⟨z+delta A k v,by rw [map_add,← T.third,hw,add_sub_cancel]⟩

theorem bijective (h : ∀ k, Function.Bijective (T.ambient k)) (g : ∀ k, Function.Bijective (T.closed k)) :
    Function.Bijective (T.pair k) :=
  ⟨T.mono k (h k).1 (h _).2 (g _).1,T.epi k (h k).2 (g k).1 (g _).2⟩

end Comparison

end Compare

/-!
## Five-lemma comparison for a map of pairs
-/

section Extend

open Cech AlgebraicPairs Embeddings
open scoped Classical

variable {m : ℕ}

variable {K : Type} [Field K] (A : Covering m K)

variable [Algebra ℂ K] {A} {B C : Covering m K} [∀ i, Algebra.FiniteType K (A.ring i)]
    [∀ i, Algebra.FiniteType K (B.ring i)] [∀ i, Algebra.FiniteType K (C.ring i)]
    (f : Hom A B)

theorem functor_comp (g : Hom B C) (k : ℕ) :
    Homotopy.functor (g.comp f) k = (Homotopy.functor g k).comp (Homotopy.functor f k) :=
  (generators A).action_comp (generators B) (generators C) f g

def comparison : Comparison A B where
  pair := Homotopy.functor f
  ambient := Homotopy.functor (absoluteMap f)
  closed := Homotopy.functor (partMap f)
  first k x := by
    unfold into
    rw [← LinearMap.comp_apply,← LinearMap.comp_apply,← functor_comp,← functor_comp,restrict_eq]
  second k x := by
    unfold out
    rw [← LinearMap.comp_apply,← LinearMap.comp_apply,← functor_comp,← functor_comp,boundary_eq]
  third k x := natural f k x

theorem bijective (h : ∀ k, Function.Bijective (Homotopy.functor (absoluteMap f) k))
    (g : ∀ k, Function.Bijective (Homotopy.functor (partMap f) k)) (k : ℕ) :
    Function.Bijective (Homotopy.functor f k) :=
  (comparison f).bijective k h g

end Extend

end
end SharpPeriods.FormalPair
