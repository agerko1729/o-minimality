module

public import PeriodFiniteHodge.Form

@[expose] public section

/-!
# Composition and local comparison of the inverse dual transports
-/

noncomputable section

open Set Function Module
open scoped Classical ComplexOrder

namespace SharpPeriods.FiniteHodge

open CategoryTheory AlgebraicGeometry GeometricPeriods
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

open AlgebraicBundle
variable {s t u : Schemes.Point S} (γ : Path s t) (δ : Path t u)

abbrev path := RationalHodge.chain P.space P.degree P.stable γ 1 γ.target

theorem traveled (a : P.cycles s) : P.Travels γ a (path P γ a) :=
  (RationalHodge.enters P.space P.degree P.stable γ 1 γ.target a).symm

theorem in_chart (D : Image P) (a : P.cycles s) :
    D.dual t (path P γ a) = parallel D.F (.mk γ) (D.dual s a) := D.travel γ (traveled P γ a)

theorem compose (a : P.cycles s) : path P (γ.trans δ) a = path P δ (path P γ a) := by
  let D := GeometricGlobal.image P 0
  apply (D.dual u).injective
  rw [in_chart P (γ.trans δ) D a,in_chart P δ D (path P γ a),in_chart P γ D a,Path.Homotopic.Quotient.mk_trans,parallel_trans,LinearEquiv.trans_apply]

theorem cancel_path (a : P.cycles s) : path P γ.symm (path P γ a) = a := by
  let D := GeometricGlobal.image P 0
  apply (D.dual s).injective
  rw [in_chart P γ.symm D (path P γ a),in_chart P γ D a,← LinearEquiv.trans_apply,← parallel_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm,parallel_refl,LinearEquiv.refl_apply]

theorem response (v : MixedComparison.V P s) (a : P.cycles s) : Move P γ v (path P γ a) = v a :=
  RationalHodge.evaluate _ _ _ _ _ _ _ _

theorem join : Move P (γ.trans δ) = (Move P γ).trans (Move P δ) := by
  refine LinearEquiv.ext fun v => LinearMap.ext fun b => ?_
  obtain ⟨a,rfl⟩ := (path P (γ.trans δ)).surjective b
  rw [LinearEquiv.trans_apply]
  refine (response P (γ.trans δ) v a).trans ?_
  rw [compose P γ δ a]
  exact ((response P δ _ _).trans (response P γ v a)).symm

theorem undo (v : MixedComparison.V P s) : Move P γ.symm (Move P γ v) = v := by
  refine LinearMap.ext fun b => ?_
  conv_lhs => rw [← cancel_path P γ b]
  exact (response P γ.symm _ _).trans (response P γ v b)

theorem reverse : Move P γ.symm = (Move P γ).symm := by
  refine LinearEquiv.ext fun v => ?_
  obtain ⟨v,rfl⟩ := (Move P γ).surjective v
  rw [undo,LinearEquiv.symm_apply_apply]

theorem follows {a : ∀ x, MixedComparison.V P x} {U : Set (Schemes.Point S)}
    (h : P.space.Flat P.degree U a) (he : ∀ i, γ i ∈ U) : a t = Move P γ (a s) := by
  refine LinearMap.ext fun b => ?_
  obtain ⟨w,rfl⟩ := (path P γ).surjective b
  exact (h γ he w _ (traveled P γ w)).symm.trans (response P γ _ w).symm

end SharpPeriods.FiniteHodge
