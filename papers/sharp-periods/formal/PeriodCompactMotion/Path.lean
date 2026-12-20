module

public import PeriodCompactMotion.Labels

@[expose] public section

/-!
# Every relative edge over a parameter path follows a single labelled section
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


abbrev space := (G.bundle.pull γ).right
abbrev markedPath : Set (space (G:=G) γ) := {z | z.val.2∈G.bundle.boundary (γ z.val.1)}
def clock : C(space (G:=G) γ,I) := ⟨fun t => t.val.1,continuous_fst.comp continuous_subtype_val⟩
def image : C(space (G:=G) γ,X) :=
  ⟨fun t => L.coord t.val.2,L.coord.continuous.comp (continuous_snd.comp continuous_subtype_val)⟩

theorem tracks (τ : Simp (space (G:=G) γ) 1) (v : τ∈within (markedPath γ) 1) :
    ∃ j,(L.image γ).comp τ=((L.mark j).comp γ.toContinuousMap).comp ((clock γ).comp τ) := by
  let a := (L.image γ).comp τ
  let b (j) := ((L.mark j).comp γ.toContinuousMap).comp ((clock γ).comp τ)
  let C (j) := {t | a t=b j t}
  have h (z) : ∃ j,z∈C j := by
    obtain ⟨j,r⟩ := L.boundary _ _ (τ z).property (v z)
    exact ⟨j,r.symm⟩
  have t (i) : IsClosed (C i) := isClosed_eq a.continuous (b i).continuous
  obtain ⟨i,q⟩ := h (.single 0)
  have d : (C i)ᶜ=⋃j:{j : Fin n // j≠i},C j := by
    ext z
    rw [mem_compl_iff,mem_iUnion]
    constructor
    · intro p
      obtain ⟨j,r⟩ := h z
      exact ⟨⟨j,fun g => p (g ▸ r)⟩,r⟩
    rintro ⟨j,g⟩ p
    exact j.property ((L.distinct _) (g.symm.trans p))
  have m : IsClopen (C i) := ⟨t i,isClosed_compl_iff.mp (by rw [d];exact isClosed_iUnion_of_finite fun j => t j)⟩
  exact ⟨i,ContinuousMap.ext (eq_univ_iff_forall.mp (m.eq_univ ⟨_,q⟩))⟩

def Routes (f : Raw X 1) (p : I → Fin n → ℂ) := ∀ j,
  pull (Y:=TopCat.of I) ((L.mark j).comp γ.toContinuousMap) f=delta (X:=TopCat.of I) (fun t => p t j)

def function (p : I → Fin n → ℂ) (z : space (G:=G) γ) :=
  L.value (γ z.val.1) (p z.val.1) (L.image γ z)

def adjusted (f : Raw X 1) (p : I → Fin n → ℂ) : Raw (space (G:=G) γ) 1 :=
  pull (L.image γ) f-delta (L.function γ p)

end Marking


end SharpPeriods.CompactMotion
