module

public import PeriodHypercover.Factor
public import PeriodHypercover.Lifts

@[expose] public section

/-!
# Compact lifting for finitely many faces at once
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Filter Function Hypercover
open scoped Topology Classical

variable {ι X Y : Type} [Finite ι] [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

theorem lifts_power (h : Lifts f) : Lifts (fun x : ι → X => f ∘ x) := by
  let _ := Fintype.ofFinite ι
  intro z b hz
  let P (i : ι) (φ : ℕ → ℕ) := ∃ (u : ℕ → X) (a : X), Tendsto u atTop (𝓝 a) ∧
    f a = b i ∧ ∀ n, f (u n) = z (φ n) i
  have he (t : Finset ι) : ∃ φ, StrictMono φ ∧ ∀ i ∈ t, P i φ := by
    induction t using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,by simp⟩
    | insert i t _ ih =>
      obtain ⟨φ,hφ,hq⟩ := ih
      obtain ⟨ψ,x,a,hψ,hx,ha,hw⟩ := h _ _ ((tendsto_pi_nhds.mp hz i).comp hφ.tendsto_atTop)
      refine ⟨φ ∘ ψ,hφ.comp hψ,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨x,a,hx,ha,hw⟩
      obtain ⟨u,v,hu,hv,hz⟩ := hq j hj
      exact ⟨u ∘ ψ,v,hu.comp hψ.tendsto_atTop,hv,fun n => hz _⟩
  obtain ⟨φ,hφ,hh⟩ := he Finset.univ
  choose x a hx ha hw using fun i => hh i (Finset.mem_univ i)
  exact ⟨φ,fun n i => x i n,a,hφ,tendsto_pi_nhds.mpr hx,funext ha,fun n => funext fun i => hw i n⟩

theorem end_id {n : ℕ} (f : Arrow n n) (h : Injective f) : f = OrderHom.id := by
  have e := f.monotone.strictMono_of_injective h
  exact DFunLike.ext _ _ (congrFun e.eq_id)

end SharpPeriods.Hyperdescent
