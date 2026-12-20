module

public import PeriodCompactMotion.Path

@[expose] public section

/-!
# One cohomology class over the interval supplies the corrected periods on every fiber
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


variable {f : Raw X 1} (u : diff f=0) {p : I → Fin n → ℂ} (t : L.Routes γ f p)
include u t
theorem corrected : Cycle (markedPath γ) (L.adjusted γ f p) := by
  obtain ⟨_,h⟩ := PureCup.exists_class (closed_pull (L.image γ) u)
  refine ⟨(h.sub (coboundary (L.function γ p))).closed,fun τ q => ?_⟩
  obtain ⟨j,e⟩ := L.tracks γ τ q
  have m (z) : L.function γ p (τ z)=p (clock γ (τ z)) j := by
    unfold function
    have k : L.image γ (τ z)=L.mark j (γ (τ z).val.1) := DFunLike.congr_fun e z
    rw [k,at_mark];rfl
  change f ((L.image γ).comp τ)-(L.function γ p (τ (.single 1))-L.function γ p (τ (.single 0)))=0
  rw [m,m,e]
  exact sub_eq_zero.mpr (congrFun (t j) ((clock γ).comp τ))

theorem includes (s : I) {z : S} (q : γ s=z) :
    RelativeBetti.pull 1 (Monodromy.entry G γ s q) (cls (X:=space (G:=G) γ) (M:=markedPath γ) (L.corrected γ u t))=
      L.period z f u-L.shift z (p s) := by
  subst z
  let w := γ s
  let a := cls (points (L.finite w) u)
  let b := L.label w (p s)
  have v := natural (X:=(G.bundle.fiber w).right) (Y:=space (G:=G) γ) (G.bundle.includeAt γ s rfl) (reads (L.corrected γ u t))
  have m := natural (X:=(G.bundle.fiber w).right) (Y:=X) (L.map w) (difference (reads (points (L.finite w) u)) (change (L.finite w) (L.value w (p s))))
  have j : RelativeBetti.pull 1 (G.bundle.includeAt γ s rfl) (cls (X:=space (G:=G) γ) (M:=markedPath γ) (L.corrected γ u t))=
      RelativeBetti.pull 1 (L.map w) (a-b) := v.unique m
  erw [Monodromy.entry,BettiModel.compound,j,←BettiModel.compound,map_sub]
  rfl

end Marking


end SharpPeriods.CompactMotion
