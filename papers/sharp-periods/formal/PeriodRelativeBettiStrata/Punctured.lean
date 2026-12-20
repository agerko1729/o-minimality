module

public import PeriodRelativeBettiStrata.Line
public import PeriodRelativeBettiStrata.Restrict
public import PeriodAlgebraicPairs.Away

@[expose] public section

/-!
# Fiber inclusion for affine maps over the punctured complex line
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set Topology
open scoped Classical AffineRings

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {t : A} {w : Finset A} {D : Finset ℂ} {V : Set ℂ} (h : Good t w D)

theorem Good.mobile (h : Good t w D) : Mobile (coordinate t) (Same w) (D : Set ℂ)ᶜ := h

variable [ContractibleSpace V] (hv : Disjoint V (D : Set ℂ)) {z : ℂ} (hz : z ∈ V)

include h hv hz in
theorem Good.inserts : Inserts (coordinate t) V z :=
  h.mobile.inserts (AffineRings.continuous_eval t) (disjoint_left.mp hv) hz

variable (p : Polynomial ℂ) (B : Type) [CommRing B] [Algebra ℂ B] [Algebra A B]
  [IsScalarTower ℂ A B] [IsLocalization.Away (Polynomial.aeval t p) B]

include h hv hz in
/-- The same exceptional set works after inverting any polynomial in
the base coordinate wherever its evaluation does not vanish. -/
theorem Good.localized (hp : ∀ v ∈ V, p.eval v ≠ 0) : Inserts (coordinate (algebraMap A B t)) V z := by
  let q : Pt B → Pt A := fun x => x.comp (IsScalarTower.toAlgHom ℂ A B)
  obtain ⟨P,_⟩ := h.mobile.parallel ⟨Subtype.val,continuous_subtype_val⟩
    (fun v : V => disjoint_left.mp hv v.property) ⟨z,hz⟩
  have hr (x : Pt A) (hx : coordinate t x ∈ V) : x ∈ range q := by
    rw [show range q = AffineRings.basic (Polynomial.aeval t p) from AffineRings.Away.range_eq _ _]
    change x (Polynomial.aeval t p) ≠ 0
    rw [← Polynomial.aeval_algHom_apply x]
    simpa [coordinate] using hp (coordinate t x) hx
  obtain ⟨F,_⟩ := P.restrict q (AffineRings.Away.embedding (Polynomial.aeval t p) B).isEmbedding
    (fun v x => iff_of_true (hr x.val ((congrArg (· ∈ V) x.2).mpr hz))
      (hr _ ((congrArg (· ∈ V) (P.e v x).2).mpr v.property)))
  exact F.inserts (AffineRings.continuous_eval (algebraMap A B t)) hz

end SharpPeriods.RelativeBetti.Strata
