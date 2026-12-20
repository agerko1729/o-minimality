module

public import PeriodBettiModel.Transport

@[expose] public section

/-!
# Horizontal sections and parallel filtrations by path transport
-/

noncomputable section

namespace SharpPeriods.BettiModel

open Set Function CategoryTheory RelativeBetti Cycles.Transport unitInterval
open scoped Topology
set_option autoImplicit false

variable {S X Y Z : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]


variable (F : Family S X) (k : ℕ) (h : Local.Stable F) {s t : S}
abbrev move (γ : Path s t) := RationalHodge.along F k h γ 1 γ.target

theorem travels (γ : Path s t) (a : F.hom k s) (b : F.hom k t) :
    F.Travels k γ a b ↔ RationalHodge.chain F k h γ 1 γ.target a=b := by
  have e : F.Travels k γ a (RationalHodge.chain F k h γ 1 γ.target a) :=
    (RationalHodge.enters F k h γ 1 γ.target a).symm
  exact ⟨fun z => (Local.travels F k γ h a).unique e z,fun p => p ▸ e⟩

theorem flat (U : Set S) (v : ∀ x,F.V k x) :
    F.Flat k U v ↔ ∀ {x y : S} (γ : Path x y),(∀ i,γ i ∈ U) → move F k h γ (v x)=v y := by
  constructor
  · intro t x y γ p
    apply LinearMap.ext
    intro b
    obtain ⟨a,rfl⟩ := (RationalHodge.chain F k h γ 1 γ.target).surjective b
    exact (RationalHodge.evaluate F k h γ 1 γ.target a _).trans
      (t γ p _ _ ((travels F k h γ _ _).mpr rfl))
  intro t x y γ p a b hab
  rw [← (travels F k h γ a b).mp hab,← t γ p]
  exact (RationalHodge.evaluate F k h γ 1 γ.target a _).symm

theorem parallel (j : Joins S) (C : ∀ x,F.V k x → Prop)
    (a : ∀ {x y : S} (γ : Path x y) v,C y (move F k h γ v) ↔ C x v) :
    Hodge.Parallel (F.germs k) C := by
  rintro x v ⟨U,hU,hv⟩
  filter_upwards [j x U hU] with y hy
  obtain ⟨γ,b⟩ := hy
  rw [← (flat F k h U v).mp hv γ b]
  exact a γ _


end SharpPeriods.BettiModel
