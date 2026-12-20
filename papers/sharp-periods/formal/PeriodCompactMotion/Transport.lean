module

public import PeriodCompactMotion.Adjusted

@[expose] public section

/-!
# The exact endpoint correction to cohomology transport
-/

noncomputable section

namespace SharpPeriods.CompactMotion

open Set Filter CategoryTheory
open Cycles.Chains Cycles.Transport RelativeBetti PureCup PureDisk
open RelativePotential (RepresentsForm Potential)
open scoped Classical Topology
set_option autoImplicit false
variable {X Y : TopCat.{0}} {M : Set X} {N : Set Y}
open DeligneRational (dual)
open DelignePairWeights (forget)
open Function (Injective Surjective)
open unitInterval
variable {S A : Type} [TopologicalSpace S] [TopologicalSpace A] {G : Family S A}
  [T2Space X] {n : ℕ}
namespace Marking
variable (L : Marking G X n) {x y : S} (γ : Path x y)
open PureLocal (pull closed_pull)


variable (h : Local.Stable G)
abbrev move := RationalHodge.along G 1 h γ 1 γ.target

theorem corrected_move {f : Raw X 1} (u : diff f=0) {p : I → Fin n → ℂ} (t : L.Routes γ f p) :
    move γ h (L.period x f u-L.shift x (p 0))=L.period y f u-L.shift y (p 1) := by
  rw [←L.includes γ u t 0 γ.source,←L.includes γ u t 1 γ.target]
  exact Monodromy.pathwise G 1 h γ 1 γ.target _

theorem zero_period (x : S) : L.period x 0 PureCup.zero.closed=0 := by
  have q : RepresentsForm (0:Raw X 1) (0:dual (L.marked x) 1) := fun c _ _ => by simp
  unfold period
  erw [(reads _).unique q,map_zero]

theorem flat (p : Fin n → ℂ) : move γ h (L.shift x p)=L.shift y p := by
  have t : L.Routes γ 0 (fun _ => p) := fun _ => funext fun _ => (sub_self _).symm
  have v := L.corrected_move γ h PureCup.zero.closed t
  rw [zero_period,zero_period,zero_sub,zero_sub,map_neg] at v
  exact neg_inj.mp v

theorem transport {f : Raw X 1} (u : diff f=0) {p : I → Fin n → ℂ} (t : L.Routes γ f p) :
    move γ h (L.period x f u)=L.period y f u-L.shift y (p 1-p 0) := by
  have b := L.corrected_move γ h u t
  rw [map_sub,flat] at b
  rw [map_sub]
  exact (eq_add_of_sub_eq b).trans (by abel)

omit [T2Space X] in
theorem local_route {f : Raw X 1} (p : Fin n → X → ℂ) (U : Fin n → Set X)
    (v : ∀ j,Pulls f (p j) (U j)) (b : ∀ t j,L.mark j (γ t)∈U j) :
    L.Routes γ f (fun t j => p j (L.mark j (γ t))) := by
  intro j
  funext τ
  exact v j _ (fun i => b (τ i) j)

theorem formula {f : Raw X 1} (u : diff f=0) (p : Fin n → X → ℂ) (U : Fin n → Set X)
    (v : ∀ j,Pulls f (p j) (U j)) (b : ∀ t j,L.mark j (γ t)∈U j) :
    move γ h (L.period x f u)=L.period y f u-L.shift y (fun j => p j (L.mark j y)-p j (L.mark j x)) := by
  have q := L.transport γ h u (L.local_route γ p U v b)
  simp only [γ.source,γ.target] at q
  exact q

end Marking


end SharpPeriods.CompactMotion
