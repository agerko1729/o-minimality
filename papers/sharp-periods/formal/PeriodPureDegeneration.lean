module

public import PeriodPureDegeneration.Polarization

@[expose] public section

/-! # First-page lifts and purity from diagonal Hodge numbers -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureDegeneration
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureForms
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
variable (S : Rings K G)

structure Tate : Prop where
  strict : (filtration S).Strict
  filtration_eq : ∀ k p,F S k p = if 2*p ≤ k then ⊤ else ⊥
  vanishes : ∀ m,Subsingleton (S.H (2*m+1))
  polarization : ∀ k {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V}
    (h : Hodge.Full L) (e : S.H k ≃ₗ[ℂ] V),
    Nonempty (Polarized h k (fun p => (F S k p).map e.toLinearMap)) ∧
    Opposed h k (fun p => (F S k p).map e.toLinearMap)

theorem diagonal (h : Diagonal (filtration S)) : Tate S := by
  refine ⟨strict_diag S h, fun k => diagonal_shape _ h (bounded S k),
    fun m => odd _ h (bounded S (2*m+1)),?_⟩
  intro k V _ _ L hL e
  obtain ⟨A⟩ := polarizable hL k h (bounded S k) e
  exact ⟨⟨A⟩,A.opposed⟩

structure Results : Prop where
  lift : (filtration S).Strict ↔ Lifts (filtration S)
  vanishing : ∀ k n : ℕ, Exact (filtration S) k n ↔ RowExact S k n
  tate : (∀ k n : ℕ, 2*n ≠ k → RowExact S k n) → Tate S
  betti : ∀ [∀ i,Algebra.Smooth ℂ (S.R i)] (E : S.Presentation),
    Diagonal (filtration S.abs) → ∀ k {L : Set (Module.Dual ℂ (S.space.Betti k))} (h : Hodge.Full L),
    Nonempty (Polarized h k (betti S E k)) ∧ Opposed h k (betti S E k)

structure Claims : Prop where
  forms : ∀ {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G), Results S
  canonical : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} {h : Hodge.Full L} {k : ℕ}
    {A : ℤ → Submodule ℂ V} (D : Polarized h k A), Opposed h k A ∧
      (∀ i : Fin (D.depth+1), D.H.H i = A (D.shift+i.val) ⊓
        (A (k-(D.shift+i.val))).comap (RationalHodge.conjugate h)) ∧
      ∀ x ∈ RationalHodge.fractions L, ∀ y ∈ RationalHodge.fractions L, ∃ c : ℚ, D.H.B x y = c

theorem verified : Claims where
  forms S := {
    lift := strict_iff S
    vanishing := row_exact S
    tate := fun h => diagonal S ((diagonal_iff S).mpr h)
    betti := fun E g k _ h =>
      (diagonal S.abs g).polarization k h (LinearEquiv.ofBijective (S.pair E k) (S.perfect E k)) }
  canonical D := ⟨D.opposed,D.pieces,D.rational⟩

end SharpPeriods.PureDegeneration
