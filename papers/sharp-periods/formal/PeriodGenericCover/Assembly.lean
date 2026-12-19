module

public import PeriodGenericCover.Arrangement

@[expose] public section

/-!
# Mayer–Vietoris for two independent closed arrangements
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Reducible AlgebraicPairs Cech FormalComparison.Pair SmoothProj.Closed

variable {X : Scheme.{0}} {K : Type} [Field K] [Algebra ℂ K] {f : X ⟶ Spec (.of K)}
  {m : ℕ} {R : Koszul.Face (Fin m) → Type} [∀ i, CommRing (R i)]
  [∀ i, Algebra K (R i)] [∀ i, Algebra.FiniteType K (R i)]
  {T : Sheaves.Space K R} (D : Atlas T X) {n : ℕ} (Q : Coframe.Coordinates ℂ K (Fin n))

def Good (f : X ⟶ Spec (.of K)) :=
  ∀ (W : Member X), (∀ i, AlgebraicGeometry.Smooth (W.f i ≫ f)) →
    ∀ k, Mixed.Origin (Thickening.system Q (W.diagram D) k)

variable (h : Good D Q f)

include h in
theorem layer (F : Arrangement f) {S : Set X} (s : Built F.good S) (b : Bool) (k : ℕ) :
    Geometric Q (position D ⁻¹' layers b S) k := by
  let G := fun P i => Geometric Q (position D ⁻¹' layers b P) i
  refine F.induce G ?_ ?_ ?_ k s
  · intro P i hp
    obtain ⟨Y,j,hj,hs,hp⟩ := F.member P hp
    obtain ⟨W,hw,hv⟩ := represent f j b
    dsimp only [G]
    rw [← hp,← hw,← supported,criterion]
    exact (FormalComparison.quotient Q _ i (W.support D).variety.closed_quotient).mpr (h W hv i)
  · intro P L hp hl
    dsimp only [G]
    rw [layers_union,preimage_union]
    exact initial Q _ _ hp hl
  · intro P L i hp hl ht
    dsimp only [G] at ht ⊢
    rw [layers_inter,preimage_inter] at ht
    rw [layers_union,preimage_union]
    exact binary Q _ _ i hp hl ht

include h in
/-- Use a separate collection of smooth closed sets for each
member of the pair. There are no assumptions on their mutual
intersections. -/
theorem assembly (V : Member X) (F : Fin 2 → Arrangement f)
    (hs : ∀ i, Built (F i).good (Set.range (V.f i))) (k : ℕ) :
    Mixed.Origin (Thickening.system Q (V.diagram D) k) := by
  have a := layer D Q h (F 0) (hs 0) false k
  have b := layer D Q h (F 1) (hs 1) true k
  have c := layer D Q h (F 1) (hs 1) false (k-1)
  rw [← separate_inter V,preimage_inter] at c
  have v := binary Q _ _ k a b c
  rw [← preimage_union,separate_union,← supported,criterion] at v
  exact (FormalComparison.quotient Q _ k (V.support D).variety.closed_quotient).mp v

end SharpPeriods.GenericCover
