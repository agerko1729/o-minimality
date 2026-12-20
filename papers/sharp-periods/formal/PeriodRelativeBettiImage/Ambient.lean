module

public import PeriodRelativeBettiImage.Coordinates

@[expose] public section

/-!
# Extending a relative cochain by zero on new simplices
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory TopologicalSpace Cycles.Chains
open scoped Classical

variable {X : TopCat.{0}} (Z : Set X) {U W : Opens X} {n : ℕ}

def ambient (σ : Simp U n) : Simp X n := (Cycles.Chains.incl (U : Set X)).comp σ

def inside (σ : Simp X n) (h : σ ∈ within (U : Set X) n) : Simp U n :=
  ⟨fun t => ⟨σ t,h t⟩,σ.continuous.subtype_mk _⟩

theorem lies (σ : Simp U n) : ambient σ ∈ within (U : Set X) n := fun t => (σ t).property

def read (a : co Z U n) (σ : Simp X n) : ℂ :=
  if h : σ ∈ within (U : Set X) n then value Z a (inside σ h) else 0

theorem read_ambient (a : co Z U n) (σ : Simp U n) :
    read Z a (ambient σ) = value Z a σ := by
  rw [read,dite_eq_left (lies σ)]
  rfl

theorem read_relative (a : co Z U n) {σ : Simp X n} (h : σ ∈ within Z n) :
    read Z a σ = 0 := by
  unfold read
  split
  · exact vanish Z a h
  · rfl

theorem read_res (h : U ≤ W) (a : co Z W n) {σ : Simp X n}
    (hσ : σ ∈ within (U : Set X) n) : read Z (res Z h n a) σ = read Z a σ := by
  have hw : σ ∈ within (W : Set X) n := fun x => h (hσ x)
  rw [read,dite_eq_left hσ,read,dite_eq_left hw,res_value]
  rfl

theorem agree {V : Opens X} (hu : V ≤ U) (hw : V ≤ W) (a : co Z U n) (b : co Z W n) :
    res Z hu n a = res Z hw n b ↔
      ∀ σ ∈ within (V : Set X) n, read Z a σ = read Z b σ := by
  constructor
  · intro e σ hσ
    rw [← read_res Z hu a hσ,← read_res Z hw b hσ,e]
  · intro e
    refine value_ext Z fun σ => ?_
    rw [← read_ambient,← read_ambient,read_res Z hu a (lies σ),read_res Z hw b (lies σ)]
    exact e _ (lies σ)

theorem build (v : Simp X n → ℂ) (hv : ∀ σ ∈ within Z n, v σ = 0) (U : Opens X) :
    ∃ a : co Z U n, ∀ σ ∈ within (U : Set X) n, read Z a σ = v σ := by
  obtain ⟨a,ha⟩ := values Z (U := U) (fun σ => v (ambient σ)) (fun _ h => hv _ h)
  exact ⟨a,fun σ hσ => (dite_eq_left hσ).trans (ha (inside σ hσ))⟩

theorem res_onto (h : U ≤ W) (n : ℕ) : Function.Surjective (res Z h n) := by
  intro a
  obtain ⟨b,hb⟩ := build Z (read Z a) (fun _ hσ => read_relative Z a hσ) W
  refine ⟨b,value_ext Z fun σ => ?_⟩
  rw [← read_ambient,← read_ambient,read_res Z h b (lies σ),hb _ (fun x => h (lies σ x))]

end SharpPeriods.RelativeBetti.Image
