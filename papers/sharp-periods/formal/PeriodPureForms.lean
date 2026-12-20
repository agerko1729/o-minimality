module

public import PeriodPureForms.Connection
public import PeriodPureForms.Integration

@[expose] public section

/-! # The ordinary form filtration, integration and Griffiths transversality -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureForms
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleRelative

structure Results {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G) : Prop where
  finiteRange : ∀ k, F S k 0 = ⊤ ∧ F S k (k+1) = ⊥
  scalar : ∀ k p (a : K) x, x ∈ F S k p → AlgebraicBundleBase.restricted S k a x ∈ F S k p
  baseChange : ∀ {L : Type} [CommRing L] [Algebra ℂ L] {t : K →ₐ[ℂ] L} {U : Rings L G}
    (f : AlgebraicBundleBase.Morphism t S U) k p x, x ∈ F S k p → f.coho k x ∈ F U k p
  griffiths : ∀ {n : ℕ} (T : Coframe.Coordinates ℂ K (Fin n)) (h : S.Sub T) k p i x,
    x ∈ F S k p → ((S.respects T h).operators k).d i x ∈ F S k (p-1)
  presentations : ∀ (E D : S.Presentation) k, S.pair E k = S.pair D k ∧ betti S E k = betti S D k
  perfect : ∀ [∀ i,Algebra.Smooth ℂ (S.R i)] (E : S.Presentation) k, Bijective (S.pair E k) ∧
    betti S E k 0 = ⊤ ∧ betti S E k (k+1) = ⊥ ∧
    ∀ p x, S.pair E k x ∈ betti S E k p ↔ x ∈ F S.abs k p
  periods : ∀ {L : Type} [CommRing L] [Algebra ℂ L] {t : K →ₐ[ℂ] L} {U : Rings L G}
    (f : AlgebraicBundleBase.Morphism t S U) (E : S.Presentation) (D : U.Presentation) k p x,
    x ∈ betti S E k p → (f.points.betti k).dualMap x ∈ betti U D k p

def Claims := ∀ {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G), Results S

theorem verified : Claims := fun S => {
  finiteRange := fun k => ⟨exhaustive S k le_rfl, separated S k (by omega)⟩
  scalar := fun k p a => scales S a k p
  baseChange := fun f => natural S f
  griffiths := fun T h => transverse S T h
  presentations := fun E D k => independent S E k D
  perfect := fun E k => ⟨S.perfect E k, betti_top S E k le_rfl, betti_bot S E k (by omega), detects S E k⟩
  periods := fun f E D k => betti_natural S E k f D
}

end SharpPeriods.PureForms
