module

public import Speissegger.TransitionQuestion
public import Speissegger.Coordinates
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Ordinary first-order formulas in linear coordinates

The statements and Mathlib are the only dependencies. Linear
changes of coordinates use the named addition, multiplication
and real parameters.
-/

noncomputable section
open Set FirstOrder.Language FirstOrder.Language.Structure
namespace Speissegger.TransitionQuestion
open Question
open FamilyQuestion (Given)

set_option autoImplicit false

variable {U : Set (ℝ → ℝ)} {P : Predicates}
  {ι : Type} {f g : (ι → ℝ) → ℝ}

theorem binary (op : Operation U 2)
    (hf : (univ : Set ℝ).DefinableFun (Question.language U P) f)
    (hg : (univ : Set ℝ).DefinableFun (Question.language U P) g) :
    (univ : Set ℝ).DefinableFun (Question.language U P) (fun v => value op ![f v,g v]) := by
  have hh : (univ : Set ℝ).DefinableMap (Question.language U P) (fun v => ![f v,g v]) := by
    intro i
    fin_cases i
    · exact hf
    exact hg
  have hn : (univ : Set ℝ).DefinableFun (Question.language U P) (value op) :=
    Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (L := Question.language U P) op)
  exact Set.DefinableFun.comp hh hn

theorem linear_function [Fintype ι] (e : (ι → ℝ) →L[ℝ] ℝ) :
    (univ : Set ℝ).DefinableFun (Question.language U P) e := by
  classical
  let c := fun i => e (Pi.single i 1)
  have he : ⇑e = (fun v => ∑ i, c i * v i) := by
    funext v
    have hh : (∑ i, v i • Pi.single i (1:ℝ)) = v := by
      simp [← Pi.single_smul,Finset.univ_sum_single]
    nth_rw 1 [← hh]
    simp [map_sum,map_smul,mul_comm,c]
  rw [he]
  have hs (s : Finset ι) : (univ : Set ℝ).DefinableFun (Question.language U P) (fun v => ∑ i ∈ s, c i * v i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (Question.language U P).definableFun_const ι (mem_univ (0:ℝ))
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have h₁ := (Question.language U P).definableFun_const ι (mem_univ (c i))
      have h₂ : (univ : Set ℝ).DefinableFun (Question.language U P) (fun v : ι → ℝ => v i) :=
        Set.DefinableFun.of_empty ((Question.language U P).definableFun_var i)
      exact binary .add (binary .multiply h₁ h₂) ih
  exact hs Finset.univ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
  {L : FirstOrder.Language} [L.Structure ℝ]

def Known (L : FirstOrder.Language) [L.Structure ℝ] (S : Set E) :=
  ∀ (ι : Type) [Fintype ι] (e : (ι → ℝ) →L[ℝ] E), (univ : Set ℝ).Definable L (e ⁻¹' S)

theorem known (h : Given (Question.language U P) S) : Known (Question.language U P) S := by
  obtain ⟨n,T,p,hT,rfl⟩ := h
  intro ι _ e
  have hf : (univ : Set ℝ).DefinableMap (Question.language U P) (p.comp e) :=
    fun i => linear_function ((ContinuousLinearMap.proj i).comp (p.comp e))
  exact hT.preimage_map hf

theorem Known.coords (h : Known L S) : InCoordinates L S := fun n => h (Fin n)

theorem Known.given [FiniteDimensional ℝ E] (h : Known L S) : Given L S := by
  let e := (Module.finBasis ℝ E).equivFunL
  refine ⟨Module.finrank ℝ E,e.symm ⁻¹' S,e.toContinuousLinearMap,h _ e.symm.toContinuousLinearMap,?_⟩
  ext x
  change x ∈ S ↔ e.symm (e x) ∈ S
  rw [e.symm_apply_apply]

end Speissegger.TransitionQuestion
