module

public import PeriodPureTwoRows.Model

@[expose] public section

/-! # The last effective Hodge step on two charts -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureHyperelliptic
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration
open PureTwoRows PureGraded PureSpan AlgebraicPairs DeRham
attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar
attribute [local instance] rowGroup rowModule kernelAdd kernelModule
attribute [local instance] overlapAdd overlapModule pairAdd pairModule lowAdd lowModule


open PureForms
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
  (P : Rings K G) (k : ℕ)

def quotientBot {W : Type} [AddCommGroup W] [Module ℂ W] (V : Submodule ℂ W) (h : V=⊥) :
    W ≃ₗ[ℂ] (W ⧸ V) :=
  LinearEquiv.ofBijective V.mkQ ⟨LinearMap.ker_eq_bot.mp (by rw [Submodule.ker_mkQ,h]),V.mkQ_surjective⟩

local instance topAdd : AddCommGroup ((filtration P).on k k) := stepsAdd _ _ _
local instance topModule : Module ℂ ((filtration P).on k k) := stepsModule _ _ _

def highest : (filtration P).on k k ≃ₗ[ℂ] Piece (filtration P) k k := by
  let V := next (filtration P) k k
  have h : V = ⊥ := by
    change (F P k ((k:ℤ)+1)).comap _ = ⊥
    rw [separated _ _ (by omega),Submodule.comap_bot,Submodule.ker_subtype]
  exact quotientBot V h

namespace Pure
variable {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module ℂ U] [Module ℂ V]
variable {A : Covering 2 K} [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)]
  {k : ℕ} {t : U →ₗ[ℂ] V} (M : Model A k t) (hs : (filtration (S A)).Strict)

def top : F (S A) k k ≃ₗ[ℂ] t.ker :=
  ((highest (S A) k).trans (comparison (S A) k k hs)).trans M.sections

theorem top_eq (x : cycles (filtration (S A)) k k) :
    (top M hs (PureGraded.cls _ k k x)).val = M.charts (x.val.val west k,x.val.val east k) := by
  change (M.sections (comparison (S A) k k hs (leading _ k k x))).val = _
  rw [on_cycle]
  change (M.sections ((image (S A) k k).mkQ _)).val = _
  rw [M.sections_eq];rfl

end Pure
end SharpPeriods.PureHyperelliptic
