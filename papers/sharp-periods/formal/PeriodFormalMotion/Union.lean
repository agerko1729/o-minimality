module

public import PeriodFormalMotion.Relative

@[expose] public section

/-!
# Joint detection of singular Gauss–Manin systems
-/

namespace SharpPeriods.FormalMotion

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Testing the restrictions of a class on the two components separately
-/

section Binary

namespace Detection

open Descent SharpPeriods.Lattice Mixed
open scoped Classical

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
  {n : ℕ} {D : Calculus K (Fin n)} (C : Connection D M)

variable {N : Type} [AddCommGroup N] [Module K N] (B : Connection D N)

def includeRight : Mixed.Hom B (Mixed.sum C B) :=
  ⟨LinearMap.inr K M N,fun i _ => Prod.ext (map_zero (C.op i)).symm rfl⟩

def projectLeft : Mixed.Hom (Mixed.sum C B) C := ⟨LinearMap.fst K M N,fun _ _ => rfl⟩

theorem generated_product (x : M × N) : x ∈ generated (Mixed.sum C B) ↔ x.1 ∈ generated C ∧ x.2 ∈ generated B := by
  constructor
  · exact fun h => ⟨generates (projectLeft C B) h,generates (Mixed.split C B).right h⟩
  · rintro ⟨h,g⟩
    have h' : (x.1,0) ∈ generated (Mixed.sum C B) := generates (Mixed.split C B).left h
    have g' : (0,x.2) ∈ generated (Mixed.sum C B) := generates (includeRight C B) g
    have he : (x.1,0) + (0,x.2) = x := Prod.ext (add_zero x.1) (zero_add x.2)
    exact he ▸ (generated (Mixed.sum C B)).add_mem h' g'

theorem undetected_product (x : M × N) : x ∈ undetected (Mixed.sum C B) ↔ x.1 ∈ undetected C ∧ x.2 ∈ undetected B := by
  constructor
  · exact fun h => ⟨invisible (projectLeft C B) h,invisible (Mixed.split C B).right h⟩
  · rintro ⟨h,g⟩
    have h' : (x.1,0) ∈ undetected (Mixed.sum C B) := invisible (Mixed.split C B).left h
    have g' : (0,x.2) ∈ undetected (Mixed.sum C B) := invisible (includeRight C B) g
    have he : (x.1,0) + (0,x.2) = x := Prod.ext (add_zero x.1) (zero_add x.2)
    exact he ▸ (undetected (Mixed.sum C B)).add_mem h' g'

end Detection

end Binary

/-!
## Partial criteria for a pair supported on a union
-/

section Union

namespace Detection

open AlgebraicPairs Embeddings
open scoped Classical

variable {m n : ℕ} {K : Type} [Field K] [Algebra ℂ K]

open FormalUnion

variable (Q : Coframe.Coordinates ℂ K (Fin n)) {A : Covering m K} [∀ i, Algebra.FiniteType K (A.ring i)]
  (U V : Support A) (k : ℕ) {r : ℕ} {Y : Fin n → Matrix (Fin r) (Fin r) K}

/-- The two restrictions are tested jointly. -/
def Components (Z : Point.Sections (Support.system Q (U.union V) k) Y) :=
  ∀ x ∈ ((U.into V k).comp Z.map).range, x.1 ∈ vanishing U.variety k → x.2 ∈ vanishing V.variety k →
    x.1 ∈ images U.variety k ∧ x.2 ∈ images V.variety k

theorem components (Z : Point.Sections (Support.system Q (U.union V) k) Y) (h : Components Q U V k Z)
    (g : Z.map.range ⊓ (U.into V k).ker ≤ generated (Support.system Q (U.union V) k)) : Admissible Z := by
  apply (equivalence Z).mp
  apply extension (frame Z) (Support.inclusion Q U V k) Z.injective _ g
  intro x hx
  obtain ⟨hu,hv⟩ := (undetected_product _ _ x).mp hx.2
  obtain ⟨iu,iv⟩ := h x hx.1 (le_vanishing _ k Q hu) (le_vanishing _ k Q hv)
  exact (generated_product _ _ x).mpr ⟨images_le _ k Q iu,images_le _ k Q iv⟩

theorem union_zero (Z : Point.Sections (Support.system Q (U.union V) 0) Y) (h : Components Q U V 0 Z) : Admissible Z := by
  refine components Q U V 0 Z h ?_
  rw [LinearMap.ker_eq_bot.mpr (U.injective V),inf_bot_eq]
  exact bot_le

theorem partial_overlap (Z : Point.Sections (Support.system Q (U.union V) (k+1)) Y) (h : Components Q U V (k+1) Z)
    (g : Z.map.range ⊓ (U.into V (k+1)).ker ≤ (images (U.inter V).variety k).map (U.delta V k)) : Admissible Z := by
  refine components Q U V _ Z h fun x hx => ?_
  obtain ⟨y,hy,rfl⟩ := g hx
  exact generates (Support.connecting Q U V k) (images_le _ k Q hy)

theorem union (Z : Point.Sections (Support.system Q (U.union V) k) Y) (h : Components Q U V k Z)
    (g : Mixed.Origin (Support.system Q (U.inter V) (k-1))) : Admissible Z := by
  cases k with
  | zero => exact union_zero Q U V Z h
  | succ k =>
    refine components Q U V _ Z h ?_
    rw [(U.mayer_vietoris V k).2.2]
    exact le_trans inf_le_right (incoming (Support.connecting Q U V k) g)

end Detection

end Union

/-!
## Branch graphs on arbitrary semialgebraic cuts
-/

section Final

namespace Detection

open AlgebraicPairs Embeddings
open scoped Classical

variable {m n : ℕ} {K : Type} [Field K] [Algebra ℂ K]

open Descent AlgebraicChart FormalUnion

variable {a r : ℕ} {W : Affine n a} (S : Point.Component W) (X : Point.Equation W r)
  (A : Covering m S.K) [∀ i, Algebra.FiniteType S.K (A.ring i)] (k : ℕ)
  (Z : Point.Sections (FormalComparison.system S A k) (X.atPoint S))

theorem graphs (hs : General.Semialgebraic W) (h : Z.map.range ⊓ vanishing A k ≤ images A k) :
    GraphsOn W X.localMatrix 1 :=
  unrestricted S X Z hs (partial_pair A k (Coframe.parameter S) Z h)

theorem pair_graphs (hs : General.Semialgebraic W) (h : ambient (Coframe.parameter S) A k Z)
    (g : Model (FormalPair.closedPart A)) : GraphsOn W X.localMatrix 1 :=
  unrestricted S X Z hs (relative (Coframe.parameter S) A k Z h (g.origin _ _))

variable (U V : Support A) (P : Point.Sections (FormalComparison.system S (U.union V).variety k) (X.atPoint S))

theorem union_graphs (hs : General.Semialgebraic W) (h : Components (Coframe.parameter S) U V k P)
    (g : Model (U.inter V).variety) : GraphsOn W X.localMatrix 1 :=
  unrestricted S X P hs (union (Coframe.parameter S) U V k P h (g.origin _ _))

end Detection

end Final

/-!
## Joint detection of singular Gauss–Manin systems
-/

section Closed

namespace Detection

open AlgebraicPairs Descent AlgebraicChart SharpPeriods.Lattice

structure Claims : Prop where
  partial_system : ∀ (K L M : Type) [Field K] [AddCommGroup L] [Module K L] [Module.Finite K L]
    [AddCommGroup M] [Module K M] (n : ℕ) (D : Calculus K (Fin n)) (B : Connection D L) (C : Connection D M)
    (f : Mixed.Hom B C), Function.Injective f.map → (Mixed.Origin B ↔ f.map.range ⊓ undetected C ≤ generated C)
  descent : ∀ (K : Type) [Field K] [Algebra ℂ K] (m : ℕ) (A B : Covering m K)
    [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)] (f : Embeddings.Hom A B),
    (∀ k, Function.Injective (Homotopy.functor f k)) → Model (FormalPair.closedPart A) →
    Model (FormalPair.absolute B) → Model (FormalPair.closedPart B) → Model (FormalPair.absolute A)
  graphs : ∀ (n a r m : ℕ) (W : Affine n a) (S : Point.Component W) (X : Point.Equation W r)
    (A : Covering m S.K) [∀ i, Algebra.FiniteType S.K (A.ring i)] (k : ℕ)
    (Z : Point.Sections (FormalComparison.system S A k) (X.atPoint S)),
    General.Semialgebraic W → Z.map.range ⊓ vanishing A k ≤ images A k → GraphsOn W X.localMatrix 1
  boundary : ∀ (n a r m : ℕ) (W : Affine n a) (S : Point.Component W) (X : Point.Equation W r)
    (A : Covering m S.K) [∀ i, Algebra.FiniteType S.K (A.ring i)] (k : ℕ)
    (Z : Point.Sections (FormalComparison.system S A k) (X.atPoint S)), General.Semialgebraic W →
    ambient (Coframe.parameter S) A k Z → Model (FormalPair.closedPart A) → GraphsOn W X.localMatrix 1
  overlap : ∀ (n a r m : ℕ) (W : Affine n a) (S : Point.Component W) (X : Point.Equation W r)
    (A : Covering m S.K) [∀ i, Algebra.FiniteType S.K (A.ring i)] (k : ℕ) (U V : FormalUnion.Support A)
    (Z : Point.Sections (FormalComparison.system S (U.union V).variety k) (X.atPoint S)), General.Semialgebraic W →
    Components (Coframe.parameter S) U V k Z → Model (U.inter V).variety → GraphsOn W X.localMatrix 1

theorem verified : Claims where
  partial_system _ _ _ _ _ _ _ _ _ _ _ _ _ f := criterion f
  descent _ _ _ _ _ _ _ _ f := Model.descent f
  graphs _ _ _ _ _ S X A _ k Z := Detection.graphs S X A k Z
  boundary _ _ _ _ _ S X A _ k Z := pair_graphs S X A k Z
  overlap _ _ _ _ _ S X A _ k U V Z := union_graphs S X A k U V Z

end Detection

end Closed

end
end SharpPeriods.FormalMotion
