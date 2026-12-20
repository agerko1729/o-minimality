module

public import PeriodPathCocycles.Square
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-!
# Every closed period has a primitive on a contractible source
-/

noncomputable section

namespace SharpPeriods.PathCocycles

open Set Function Convexity unitInterval Cycles.Chains
set_option autoImplicit false

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]


variable {u : Arc X → G} (h : Closed u)
include h

theorem Closed.homotopy {a b : C(Y,X)} (k : a.Homotopy b) (p : Arc Y) :
    u (b.comp p) = u (a.comp p) +
      u (k.evalAt (p 1)).toContinuousMap - u (k.evalAt (p 0)).toContinuousMap := by
  let f : C(I×I,X) := k.toContinuousMap.comp ⟨fun s => (s.1,p s.2),
    continuous_fst.prodMk (p.continuous.comp continuous_snd)⟩
  have e := h.square f
  have x : col f 0 = a.comp p := ContinuousMap.ext fun _ => k.apply_zero _
  have y : col f 1 = b.comp p := ContinuousMap.ext fun _ => k.apply_one _
  rw [x,y] at e
  exact eq_sub_of_add_eq' e

theorem Closed.primitive {a : C(Y,X)} {x : X} (k : (ContinuousMap.const Y x).Homotopy a) :
    Primitive (fun p => u (a.comp p)) (fun y => u (k.evalAt y).toContinuousMap) := by
  intro p
  change u (a.comp p)=_
  rw [h.homotopy k p,show (ContinuousMap.const Y x).comp p = .const I x from rfl,h.const,zero_add]

theorem Closed.contractible [ContractibleSpace X] : ∃ v,Primitive u v := by
  obtain ⟨x,⟨e⟩⟩ := id_nullhomotopic X
  exact ⟨_,h.primitive e.symm⟩

theorem Closed.interval (p : Arc X) :
    ∃ v : I → G,∀ a : Arc I,u (p.comp a)=v (a 1)-v (a 0) := by
  let _ : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  exact (h.pull p).contractible


end SharpPeriods.PathCocycles
