module

public import PeriodRelativeBettiStrata.Parallel

@[expose] public section

/-!
# Products over contractible subsets and the inclusion of each fiber
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set unitInterval
open scoped Classical

variable {B X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {u : X → Y}

def Mobile (u : X → Y) (R : X → X → Prop) (D : Set Y) := ∀ (B : Type) [MetricSpace B]
  (a : B × I → Y), Continuous a → (∀ p, a p ∈ D) → ∃ F : Isotopy u a, ∀ p x, R x.1 (F.e p x).1

def Parallel.Keeps [TopologicalSpace B] {g : B → Y} {s : Y}
    (P : Parallel u g s) (R : X → X → Prop) := ∀ p x, R x.1 (P.e p x).1

variable {R : X → X → Prop} {D V : Set Y}

theorem Mobile.parallel [MetricSpace B] [ContractibleSpace B] (h : Mobile u R D)
    (g : C(B,Y)) (hg : ∀ b, g b ∈ D) (b : B) : ∃ P : Parallel u g (g b), P.Keeps R := by
  obtain ⟨H⟩ := expand b
  let a : B × I → Y := fun p => g (H (p.2,p.1))
  obtain ⟨F,hF⟩ := h B a (g.continuous.comp (H.continuous.comp (continuous_snd.prodMk continuous_fst))) (fun p => hg _)
  have h₀ (v) : a (v,0) = g b := congrArg g (H.apply_zero v)
  have h₁ (v) : a (v,1) = g v := congrArg g (H.apply_one v)
  exact ⟨F.finish h₀ h₁,fun v x => hF (v,1) ⟨x.1,x.2.trans (h₀ v).symm⟩⟩

def Inserts (u : X → Y) (V : Set Y) (s : Y) :=
  ∃ e : ContinuousMap.HomotopyEquiv (Fiber u s) ↥(u ⁻¹' V), ∀ x, (e.toFun x).val = x.val

theorem Parallel.inserts [ContractibleSpace V] (hu : Continuous u) {s z : Y}
    (P : Parallel u ((↑) : V → Y) s) (hz : z ∈ V) : Inserts u V z := by
  refine ⟨(P.inclusion ⟨z,hz⟩).trans (unroll hu V).toHomotopyEquiv,fun x => ?_⟩
  change ((P.inclusion ⟨z,hz⟩).toFun x).1.2 = x.1
  rw [P.inclusion_eq]

theorem Mobile.inserts [TopologicalSpace.MetrizableSpace V] [ContractibleSpace V]
    (h : Mobile u R D) (hu : Continuous u) (hv : V ⊆ D) {z : Y} (hz : z ∈ V) : Inserts u V z := by
  let _ := TopologicalSpace.metrizableSpaceMetric V
  obtain ⟨P,_⟩ := h.parallel ⟨Subtype.val,continuous_subtype_val⟩ (fun v => hv v.2) ⟨z,hz⟩
  exact P.inserts hu hz

end SharpPeriods.RelativeBetti.Strata
