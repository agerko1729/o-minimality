module

public import PeriodAlgebraicPairs.Charts
public import PeriodAlgebraicPairs.RelativeGraph

@[expose] public section

/-!
# Algebraic Čech classes on an arbitrary pair

The period depends on the completed class and
the ordinary relative Betti class. All analytic
and semialgebraic data follow from the finite
systems of generators for the coordinate rings.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Cycles.Chains SharpPeriods.Cech SharpPeriods.AffineRings
open SharpPeriods.Boxes SharpLN.Filtration
open scoped Classical TensorProduct

namespace SharpPeriods.AlgebraicPairs.Covering.Atlas

variable {m k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    {E : Layout A.cochains} {X : Type} [TopologicalSpace X]
    {B : Transport.Bundle E.base.Ambient X} {U : Set E.base.Ambient} {F : Family B U m}
    (P : A.Atlas E F) (c : A.cochains.Cohomology k)

def pairing := ordinary P.realize (E.geometry A.constant A.cancel k)
  (E.realize A.constant) Subset.rfl (subset_univ _) c

variable {t : E.base.Ambient} (ht : t ∈ U)

def Integrates (u : (Transport.singular k).obj (B.fiber t) →ₗ[ℂ] ℂ) :=
  Computes P.realize (E.geometry A.constant A.cancel k) (E.realize A.constant) c ht u

theorem integrates : P.Integrates c ht ((P.pairing c).value t) :=
  computes _ _ _ Subset.rfl (subset_univ _) c ht

theorem unique : ∃! u, P.Integrates c ht u :=
  AlgebraicPairs.unique _ _ _ Subset.rfl (subset_univ _) c ht

theorem comparison (s : Point K) (hs : E.base.store s ∈ U) :
    letI := s.toRingHom.toAlgebra
    ∃! u : (ℂ ⊗[K] A.cochains.Cohomology k) →ₗ[ℂ] Module.Dual ℂ ((Transport.singular k).obj (B.fiber (E.base.store s))),
      ∀ z, P.Integrates z hs (u (1 ⊗ₜ[K] z)) := by
  let _ := s.toRingHom.toAlgebra
  exact fiber_map P.realize _ _ Subset.rfl (subset_univ _) hs (E.over_point A.constant s)

variable {b l N r : ℕ} {Z : Branch b E.base.dim l N r} {W : Transport.Bundle E.base.Ambient Z.Space}
    {H : Family W U m} (Q : A.Atlas E H) (he : Z.pairing = Q.pairing c) (hs : ∀ y ∈ Z.domain, suffix y ∈ U)

include he hs in
theorem formal : Formal Z :=
  AlgebraicPairs.formal Q.realize _ _ Subset.rfl (subset_univ _) c he hs (E.semialgebraic A.constant)

include he hs in
theorem definable {L : Assignment} (hL : Converse.Integrals L) : Converse.Def L Z.graph :=
  (formal c Q he hs).definable hL

include he hs in
theorem given (h : (E.presentation A.constant A.cancel c).Bounded N) : AlgebraicPairs.Given Z :=
  AlgebraicPairs.given Q.realize _ _ Subset.rfl (subset_univ _) c he hs h

theorem uniform (E : Layout A.cochains) (z : A.cochains.Cohomology k) :
    ∃ d, ∀ b l N r (Z : Branch b E.base.dim l N r) (W : Transport.Bundle E.base.Ambient Z.Space)
      (U : Set E.base.Ambient) (H : Family W U m) (Q : A.Atlas E H),
      Z.pairing = Q.pairing z → (∀ y ∈ Z.domain, suffix y ∈ U) → Z.Price (Counts.upper 582 (max N d)) := by
  obtain ⟨d,hd⟩ := E.uniform A.constant A.cancel z
  refine ⟨d,fun _ _ _ _ Z _ _ _ Q he hs => ?_⟩
  let Y := Cech.asDiagram Z
    (values Q.realize (E.geometry A.constant A.cancel k) (E.realize A.constant) Subset.rfl (subset_univ _) z) he hs
  exact hd _ _ _ _ Y rfl

end SharpPeriods.AlgebraicPairs.Covering.Atlas

end

/-!
## The relative complex of two ideals

An affine pair with ideals I contained in J uses
a single chart. The relative term lies in column
one and restriction has sign +1.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Cech SharpPeriods.AffineRings
open scoped Classical

namespace SharpPeriods.AlgebraicPairs

variable (K A : Type) [CommRing K] [CommRing A] [Algebra K A]

structure ClosedPair where
  whole : Ideal A
  part : Ideal A
  le : whole ≤ part

namespace ClosedPair

variable {A} (P : ClosedPair A)

def ideal (i : Index 1) := if 0 ∈ setAt i then P.part else P.whole

theorem whole_le (i : Index 1) : P.whole ≤ P.ideal i := by
  unfold ideal
  split <;> first | exact P.le | exact le_rfl

theorem mono {i j : Index 1} (h : Le i j) : P.ideal i ≤ P.ideal j := by
  by_cases hi : 0 ∈ setAt i
  · simp only [ideal,hi,h hi,ite_true,le_refl]
  rw [ideal,ite_eq_right hi]
  exact P.whole_le j

abbrev complex : Covering 1 K where
  ring _ := A
  ideal := P.ideal
  restrict _ _ _ := AlgHom.id K A
  comp _ _ _ _ _ := rfl
  id _ := rfl
  along _ _ h := P.mono h

variable {K} [Algebra ℂ K] [Algebra ℂ A] [IsScalarTower ℂ K A] (S : Affine K) (E : Affine A)

abbrev layout : Layout (P.complex K).cochains := ⟨S,fun _ => E⟩

def parameter (x : Point A) := S.store (x.comp (IsScalarTower.toAlgHom ℂ K A))

def bundle : Transport.Bundle S.Ambient (Point A) :=
  ⟨fun t => {x ∈ V P.whole | parameter S x = t},fun _ => V P.part⟩

def family : Family (P.bundle S) univ 1 where
  charts _ _ := univ
  isOpen _ := isOpen_univ
  covers _ _ _ _ := ⟨0,mem_univ _⟩

theorem locus (i : Index 1) (t : S.Ambient) (x : Point A) :
    x ∈ (P.family S).locus i t ↔ x ∈ V (P.ideal i) ∧ parameter S x = t := by
  constructor
  · rintro ⟨⟨hx,ht⟩,h⟩
    refine ⟨?_,ht⟩
    by_cases hi : 0 ∈ setAt i
    · rw [ideal,ite_eq_left hi]
      exact h 0 hi
    rwa [ideal,ite_eq_right hi]
  rintro ⟨hx,ht⟩
  refine ⟨⟨(P.whole_le i).trans hx,ht⟩,?_⟩
  intro j
  refine Fin.cases (fun h => ?_) (fun _ _ => ?_) j
  · rwa [ideal,ite_eq_left h] at hx
  exact mem_univ _

def atlas : (P.complex K).Atlas (P.layout S E) (P.family S) where
  chart _ x := x.val
  embedding _ := Topology.IsEmbedding.subtypeVal
  image t _ i := by
    ext x
    rw [P.locus S]
    exact ⟨fun ⟨y,hy,he⟩ => he ▸ And.intro y.2 hy,fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  comm _ _ _ _ := rfl

end ClosedPair
end SharpPeriods.AlgebraicPairs

end

/-!
## The graph bound for algebraic pairs

The existential constant depends on the geometry
and completed class. The cuts, parameters and
transported relative homology classes may vary.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Cech SharpPeriods.AffineRings
open SharpPeriods.Boxes SharpLN.Filtration
open scoped Classical TensorProduct

namespace SharpPeriods.AlgebraicPairs

variable {a b l k m : ℕ} {X : Type} [TopologicalSpace X]

def graph (W : Set (RealSpace (b+a))) (f : RealSpace (b+a) → ℂ) (v : Fin l → ℂ →L[ℝ] ℝ) :=
  branchGraph W (fun x y => y = fun i => v i (f x))

def Bounded (U : Set (RealSpace a)) (p : Pairing a X) (d : ℕ) : Prop :=
  ∀ b l r (I : Type) (W : Set (RealSpace (b+a))) (label : RealSpace (b+a) → I)
    (s : Finset (SharpLN.SmoothSA.Pol (b+a+r))) (f : RealSpace (b+a) → ℂ) (v : Fin l → ℂ →L[ℝ] ℝ),
    l ≤ 2 → CutDomain s W label → (∀ z ∈ W, suffix z ∈ U) → p.Continuation W label f →
      let g := Counts.upper 582 (max (b+a+2) d)
      Psi (b+l) (graph W f v) g ((g+3)*(testBudget s+g+2)^cadExponent (b+a+r)) ∧
        ∀ L : Assignment, Converse.Integrals L → Converse.Def L (graph W f v)

namespace Covering.Atlas

variable {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    {E : Layout A.cochains} {B : Transport.Bundle E.base.Ambient X} {U : Set E.base.Ambient} {F : Family B U m}
    (P : A.Atlas E F) (z : A.cochains.Cohomology k)

theorem bounded : ∃ d, Bounded U (P.pairing z) d := by
  obtain ⟨d,hd⟩ := E.uniform A.constant A.cancel z
  refine ⟨d,fun b l r I W label s f v hl hs hW hf => ?_⟩
  let H := values P.realize (E.geometry A.constant A.cancel k) (E.realize A.constant) Subset.rfl (subset_univ _) z
  let Y : Diagram.Branch b E.base.dim l (b+E.base.dim+2) r :=
    ⟨le_rfl,hl,I,label,W,s,hs,H.total,v,f,(H.continuation hW).mp hf⟩
  exact ⟨hd _ _ _ _ Y rfl,fun _ hL => E.definable A.constant A.cancel z (Z := Y) rfl hL⟩

end Covering.Atlas

namespace ClosedPair

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [Algebra ℂ K] [Nontrivial K]
    [Algebra ℂ A] [IsScalarTower ℂ K A] (P : ClosedPair A)
    [Algebra.FiniteType ℂ K] [Algebra.FiniteType ℂ A]

abbrev canonical := P.atlas (affine K) (affine A)

def period (z : (P.complex K).cochains.Cohomology k) := (P.canonical (K := K)).pairing z

theorem graph_bound (z : (P.complex K).cochains.Cohomology k) : ∃ d, Bounded univ (P.period z) d :=
  (P.canonical (K := K)).bounded z

theorem comparison (s : Point K) :
    letI := s.toRingHom.toAlgebra
    ∃! u : (ℂ ⊗[K] (P.complex K).cochains.Cohomology k) →ₗ[ℂ]
        Module.Dual ℂ ((Transport.singular k).obj ((P.bundle (affine K)).fiber ((affine K).store s))),
      ∀ z, (P.canonical (K := K)).Integrates z (mem_univ _) (u (1 ⊗ₜ[K] z)) :=
  (P.canonical (K := K)).comparison s (mem_univ _)

end ClosedPair
end SharpPeriods.AlgebraicPairs