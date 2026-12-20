module

public import PeriodRelativeBettiStack.Classes
public import PeriodRelativeBettiResolve.Frame

@[expose] public section

/-!
# Naturality on representatives in stacked and original diagrams
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Stack

open scoped BigOperators

open Cycles.Chains
open scoped Classical

variable {G : Diagram.Shape} {N : ℕ} {S R : Diagram.System G} {T U : Diagram.System (shape G N)}
  {g : ∀ j, C(T.X j,S.X (slot G N j).1)} {r : ∀ j, C(U.X j,R.X (slot G N j).1)}

theorem natural (l : T.Morphism U) (u : S.Morphism R)
    (he : ∀ j x, u.map (slot G N j).1 (g j x) = r j (l.map j x)) (z : T.Total) :
    u.lift (project S T g z) = project R U r (l.lift z) := by
  funext n i
  change mapping (u.map i) n (project S T g z n i) = _
  simp only [project_apply,Finset.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · by_cases hi : i = (slot G N j).1
    · subst i
      rw [Pi.single_eq_same,Pi.single_eq_same]
      change _ = mapping (r j) n (mapping (l.map j) n (z n j))
      rw [← mapping_comp,← mapping_comp,show (u.map _).comp (g j) = (r j).comp (l.map j) from ContinuousMap.ext (he j)]
    simp [hi]
  exact map_zero _

theorem model_cancel (p : Pair.Model T U) (h : T.Cancel) : U.Cancel :=
  h.transfer (p.symm.forward.coarsens (fun j => (p.homeo j).symm.injective))

variable {s : ∀ j, C(U.X j,S.X (slot G N j).1)} {k : ℕ}

theorem move (p : Pair.Model T U) (he : ∀ j x, g j x = s j (p.homeo j x)) (h : Computes S U s k) :
    Computes S T g k := by
  have e (z : T.Total) : project S T g z = project S U s (p.forward.lift z) := by
    funext n
    rw [project_apply,project_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · apply congrArg (fun x => (Pi.single (slot G N j).1 x : S.Layer n))
      change _ = mapping (s j) n (mapping (p.forward.map j) n (z n j))
      rw [← mapping_comp,show (s j).comp (p.forward.map j) = g j from ContinuousMap.ext fun x => (he j x).symm]
    rfl
  constructor
  · intro z hz; rw [e]; exact h.cycles (p.forward.cycle hz)
  · intro z hz; rw [e]; exact h.bounds (p.forward.boundary hz)
  · intro z hz hd
    rw [e] at hd
    exact p.inverse z ▸ p.symm.forward.boundary (h.kernel (p.forward.cycle hz) hd)
  intro v hv
  obtain ⟨z,hz,hc⟩ := h.onto hv
  refine ⟨_,p.symm.forward.cycle hz,?_⟩
  rwa [e,p.right]

end SharpPeriods.Hyperdescent.Stack
