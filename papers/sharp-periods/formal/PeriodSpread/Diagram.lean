module

public import PeriodSpread.Coordinates

@[expose] public section

/-!
# Arithmetic nilpotence from coherent cohomology
-/

namespace SharpPeriods.Spread

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Simultaneously extending an algebraic diagram
-/

section Diagram

open SharpPeriods.Lattice Cartan
open scoped Classical

variable {K J : Type} {I R : J → Type} [Field K] [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]

abbrev Atlas (K : Type) [Field K] (R : J → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] :=
  ∀ j, Local K (R j)

namespace Atlas

variable (P : Atlas K R)

def ring (S : Subring K) : Data.Lattice K R := ⟨S,fun j => (P j).entry S,fun j => (P j).contains S⟩

variable [Fintype J] [∀ j, Fintype (I j)] {B : Index J} {n : ℕ} {T : Data B (total (Fin n) I) R}
  {D : Calculus K (Fin n)} (h : T.Absolute D)

def Straight := ∀ i j a, (T.frame j (.inl i)).op
  ((T.frame j (.inl i)).op ((P j).patch.poly ((P j).patch.chart a))) = 0

include h in
theorem op (j : J) (i : Fin n ⊕ I j) :
    ∀ᶠ S in large K, Supports D S → MapsTo (T.frame j i).op ((P j).entry S) ((P j).entry S) := by
  filter_upwards [(P j).preserve (T.frame j i)] with S hp hs
  refine hp fun a ha => ?_
  cases i with
  | inl i => rw [h.lift]; exact (P j).contains S (hs.stable i ha)
  | inr i => rw [h.const]; exact ((P j).entry S).zero_mem

include h in
theorem overlap (i j : J) : ∀ᶠ S in large K, ∀ g : B.below i j,
    MapsTo (T.map g).ring ((P i).entry S) ((P j).entry S) ∧ ∀ b c, (T.map g).matrix b c ∈ (P j).entry S := by
  by_cases g : B.below i j
  · filter_upwards [(P i).restriction (P j) (T.map g).ring (h.scalar i j g),
      eventually_all.mpr (fun b => eventually_all.mpr (fun c => (P j).element ((T.map g).matrix b c)))] with S hg ha _
    exact ⟨hg,ha⟩
  · exact Eventually.of_forall fun _ k => (g k).elim

include h in
theorem stable : ∀ᶠ S in large K, Supports D S → Data.Stable (P.ring S) T := by
  filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr (P.op h j)),
    eventually_all.mpr (fun i => eventually_all.mpr (P.overlap h i))] with S ho hm hs
  exact ⟨fun j i => ho j i hs,fun i j g => (hm i j g).1,fun i j g => (hm i j g).2⟩

include h in
theorem regular (ht : P.Straight (T := T)) :
    ∀ᶠ S in large K, Supports D S → ∀ w : Data.Stable (P.ring S) T, w.Regular := by
  filter_upwards [eventually_all.mpr (fun j => (P j).good)] with S hw hs w i j
  exact (hw j).ordinary i _ hs (w.op _ _) (h.lift j i) (ht i j)

end Atlas

end Diagram

/-!
## Arithmetic nilpotence from coherent cohomology
-/

section Spread

open SharpPeriods.Lattice Cartan Descent Horizontal.Principal
open scoped Classical

namespace Atlas

variable {K J : Type} {I R : J → Type} [Field K] [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
  (P : Atlas K R) [Fintype J] [∀ j, Fintype (I j)] {B : Cartan.Index J} {n : ℕ}
  {T : Data B (total (Fin n) I) R} {D : Calculus K (Fin n)} (h : T.Absolute D)

theorem entries [CharZero K] {x : Cochains I R} (hx : Alternates x) :
    ∀ᶠ S in large K, x ∈ (P.ring S).space I := by
  have hp (i : J) : ∀ᶠ S in large K, ∀ t : {w : List (I i) // w.Nodup}, x i t.val ∈ (P i).entry S :=
    eventually_all.mpr fun t => (P i).element (x i t.val)
  filter_upwards [eventually_all.mpr hp] with S hS
  intro j t
  by_cases he : x j t = 0
  · rw [he]; exact ((P j).entry S).zero_mem
  · exact hS j ⟨t,(hx j).distinct (unit_two K _) t he⟩

/-- The finite-generation question involves only fixed relative
form degrees and the ordinary incidence differential. -/
def Coherent := ∀ᶠ S in large K, Supports D S → ∀ g : Data.Stable (P.ring S) h.adapted.rel,
  g.Coherent h.relative

variable {d : ℕ} [Algebra (FunctionField n) K] (E : Descent.Basis (FunctionField n) K d) (hD : Extends D ordinary)

include E hD in
theorem spread (ht : P.Straight (T := T)) (hc : P.Coherent h) : h.Spread := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap (FunctionField n) K).injective
  intro x hx
  obtain ⟨S,hS,hw,hr,hf,he⟩ := exists_support E hD
    ((P.stable h).and ((P.regular h ht).and (hc.and (P.entries hx.1))))
  exact ⟨⟨P.ring S,hw hS,hS.generated,hf hS _,hr hS _⟩,he⟩

variable {M : Type} [AddCommGroup M] [Module K M] {A : Descent.Connection D M}
  (Q : Gauss.Subquotient h.connection A)

include E hD Q in
theorem origin (ht : P.Straight (T := T)) (hc : P.Coherent h) : Cartan.Origin A :=
  ⟨J,inferInstance,I,R,inferInstance,inferInstance,inferInstance,B,T,h,P.spread h E hD ht hc,⟨Q⟩⟩

include E hD Q in
theorem arithmetic {r : ℕ} (F : Descent.Basis K M r) (ht : P.Straight (T := T)) (hc : P.Coherent h) :
    A.Arithmetic F := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap (FunctionField n) K).injective
  exact (P.origin h E hD Q ht hc).arithmetic F

end Atlas

end Spread

end
end SharpPeriods.Spread
