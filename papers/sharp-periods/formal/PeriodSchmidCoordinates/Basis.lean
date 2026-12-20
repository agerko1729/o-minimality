module

public import PeriodSchmidScale.Theorem
public import PeriodBoundaryFlag.Bases
public import PeriodRelativeMonodromy.Theorem

@[expose] public section

/-!
# Integral degrees and coordinates for a bounded increasing filtration
-/

noncomputable section

namespace SharpPeriods.SchmidCoordinates

open Set Function Module Matrix
open Exponential (Mat)
open Hodge (Vec)
open SchmidScale (weight)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V] {r : ℕ}
  {L U : Submodule ℂ V} {M : ℤ → Submodule ℂ V}


abbrev oneStep (V : Type) [AddCommGroup V] [Module ℂ V] : Fin 2 → Submodule ℂ V := ![⊥,⊤]

theorem one_mono : Monotone (oneStep V) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [oneStep]

theorem fitted [Module.Finite ℂ V] (m : Monotone M) {a b : ℤ} (ha : M a=⊥) (hb : M b=⊤) :
    ∃ B : Basis (Fin (finrank ℂ V)) ℂ V,∀ k,BoundaryFlag.Fits (range B) (M k) := by
  let F := fun k => M (-k)
  have u : Antitone F := fun _ _ h => m (neg_le_neg h)
  have s : BoundaryFlag.Compatible F (oneStep V) := by
    intro i k z h v t
    simpa [h] using (F k ⊔ oneStep V i).smul_mem z⁻¹ t
  obtain ⟨B,h⟩ := BoundaryFlag.simultaneous u (lo := -b) (hi := -a)
    (by simpa [F]) (by simpa [F]) one_mono rfl rfl s
  exact ⟨B,fun k => by simpa [oneStep,F] using h 1 (-k)⟩

theorem entry (m : Monotone M) {a b : ℤ} (ha : M a=⊥) (hb : M b=⊤) (v : V) (h : v≠0) :
    ∃ i : ℤ,∀ k,v∈M k ↔ i≤k := by
  have z : ∃ k,v∈M k := ⟨b,by rw [hb];trivial⟩
  have u : ∃ i,∀ k,v∈M k → i≤k := by
    refine ⟨a,fun k hk => ?_⟩
    by_contra t
    have w := m (le_of_not_ge t) hk
    rw [ha] at w
    exact h w
  obtain ⟨i,hi,hm⟩ := Int.exists_least_of_bdd u z
  exact ⟨i,fun k => ⟨hm k,fun hk => m hk hi⟩⟩

theorem coordinates [Module.Finite ℂ V] (m : Monotone M) {a b : ℤ} (ha : M a=⊥) (hb : M b=⊤) :
    ∃ (B : V ≃ₗ[ℂ] Vec (finrank ℂ V)) (d : Fin (finrank ℂ V) → ℤ),
      ∀ k v,v∈M k ↔ B v∈weight d k := by
  obtain ⟨B,hB⟩ := fitted m ha hb
  choose d hd using fun i => entry m ha hb (B i) (B.ne_zero i)
  refine ⟨B.equivFun,d,fun k v => ?_⟩
  rw [(hB k).coordinates v,B.equivFun_apply]
  simp only [hd,not_le]
  rfl


end SharpPeriods.SchmidCoordinates
