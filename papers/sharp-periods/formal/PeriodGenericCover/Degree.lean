module

public import PeriodGenericCover.Assembly

@[expose] public section

/-!
# Degree dependent conditions on the two closed supports
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Reducible AlgebraicPairs Cech FormalComparison.Pair SmoothProj.Closed

open scoped Classical

variable {X : Scheme.{0}} {K : Type} [Field K] [Algebra ℂ K] {f : X ⟶ Spec (.of K)}
  {m : ℕ} {R : Koszul.Face (Fin m) → Type} [∀ i, CommRing (R i)]
  [∀ i, Algebra K (R i)] [∀ i, Algebra.FiniteType K (R i)]
  {T : Sheaves.Space K R} (D : Atlas T X) {n : ℕ} (Q : Coframe.Coordinates ℂ K (Fin n))
variable (h : Good D Q f)

include h in
theorem pieces_layer {S : Set X} {k : ℕ} (C : Pieces f S k) (b : Bool) :
    Geometric Q (position D ⁻¹' layers b S) k := by
  let p := fun j => position D ⁻¹' C.side b j
  have hu : Finset.univ.sup p = position D ⁻¹' layers b S := by
    rw [← C.union,← union_inverse]
  rw [← hu]
  apply truncated Finset.univ p (Geometric Q) (binary Q) (initial Q) k Finset.univ_nonempty
  intro s _ hn hc
  let w : C.Face := ⟨s,hn,hc⟩
  obtain ⟨W,hw,hs⟩ := C.present b w
  have he : s.inf p = locus (W.support D) := by rw [supported,hw,← intersection_inverse]
  rw [he,criterion]
  exact (FormalComparison.quotient Q _ _ (W.support D).variety.closed_quotient).mpr (h W hs _)

def Tested (f : X ⟶ Spec (.of K)) (S : Set X) (k : ℕ) :=
  Nonempty (Pieces f S k) ∨ ∃ F : Arrangement f, Built F.good S

include h in
theorem tested_layer {S : Set X} {k : ℕ} (g : Tested f S k) (b : Bool) :
    Geometric Q (position D ⁻¹' layers b S) k := by
  rcases g with C | ⟨F,hf⟩
  · exact pieces_layer D Q h C.some b
  · exact layer D Q h F hf b k

/-- No test at all on the closed marking in degree zero. -/
def Eligible (f : X ⟶ Spec (.of K)) (V : Member X) (k : ℕ) :=
  Tested f (Set.range (V.f 0)) k ∧ (k ≠ 0 → Tested f (Set.range (V.f 1)) (k-1))

variable (V : Member X) (k : ℕ)

include h in
theorem degree (hV : Eligible f V k)
    (hz : Mixed.Origin (Thickening.system Q ((diagonal (V.f 1)).diagram D) k)) :
    Mixed.Origin (Thickening.system Q (V.diagram D) k) := by
  let Z := diagonal (V.f 1)
  have he : Z.set = layers true (Set.range (V.f 1)) := by
    ext x
    exact ⟨fun e => ⟨Or.inr rfl,e⟩,And.right⟩
  let A := position D ⁻¹' layers false (Set.range (V.f 0))
  let B := position D ⁻¹' layers true (Set.range (V.f 1))
  have a : Geometric Q A k := tested_layer D Q h hV.1 false
  have b : Geometric Q B k := by
    rw [show B = locus (Z.support D) by rw [supported,he],criterion]
    exact (FormalComparison.quotient Q _ k (Z.support D).variety.closed_quotient).mpr hz
  have v : Geometric Q (A ∪ B) k := by
    by_cases hk : k = 0
    · subst k;exact initial Q _ _ a b
    · have c := tested_layer D Q h (hV.2 hk) false
      rw [← separate_inter V,preimage_inter] at c
      exact binary Q _ _ k a b c
  have e : A ∪ B = locus (V.support D) := by rw [supported,← separate_union,preimage_union]
  rw [e,criterion] at v
  exact (FormalComparison.quotient Q _ k (V.support D).variety.closed_quotient).mp v

end SharpPeriods.GenericCover
