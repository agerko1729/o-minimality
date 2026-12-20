module

public import PeriodRelativeBettiResolve.Pack

@[expose] public section

/-!
# Extending homogeneous chains by zero
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory Cycles.Chains

variable (N : ℕ) {D E : Object} (f : E.Hom D)

theorem extend_slot {V : Column → Type} (P : ∀ i, V i → Prop) (q : ∀ i, ∃ z, P i z)
    (c : ∀ j, V (slot N j)) (hc : ∀ j, P (slot N j) (c j)) :
    ∃ u : ∀ i, V i, (∀ i, P i (u i)) ∧ ∀ j, u (slot N j) = c j := by
  have h (i : Column) : ∃ z, P i z ∧ ∀ j, (slot N j = i) → HEq (c j) z := by
    by_cases e : i ∈ Set.range (slot N)
    · obtain ⟨l,rfl⟩ := e
      exact ⟨c l,hc l,fun j he => by rw [slot_inj N he]⟩
    obtain ⟨z,hz⟩ := q i
    exact ⟨z,hz,fun j he => (e ⟨j,he⟩).elim⟩
  choose z hz he using h
  exact ⟨z,hz,fun j => (eq_of_heq (he _ j rfl)).symm⟩

theorem pack_onto {k : ℕ} {x : (system N f).Total} (h : x ∈ (system N f).grade k) :
    ∃ y ∈ f.cone.grade k, pack N f y = x := by
  let Q (i : Column) := degree ((fragment N f).atCol i) (k-i.level : ℤ)
  have he (i) : (fun j => x j i) ∈ Q (slot N i) := fun j hj => h j i (by
    change j+(slot N i).level ≠ k
    omega)
  obtain ⟨u,hu,he⟩ := extend_slot N (fun i z => z ∈ Q i) (fun _ => ⟨0,Submodule.zero_mem _⟩) _ he
  let y : f.cone.V := (fun i => u (.a i),fun i => u (.b i))
  have hg : y ∈ f.cone.grade k := by
    refine ⟨fun i => hu (.a i),fun i => ?_⟩
    change u (.b i) ∈ degree _ ((k:ℤ)-1-i)
    rw [show (k:ℤ)-1-i = ↑k - ↑(Column.b i).level by simp only [Column.level];omega]
    exact hu _
  have hq (i : Column) : sectionAt N f i y = u i := by cases i <;> rfl
  exact ⟨y,hg,funext fun j => funext fun i => congrFun ((hq _).trans (he i)) j⟩

end SharpPeriods.Hyperdescent.Pair
