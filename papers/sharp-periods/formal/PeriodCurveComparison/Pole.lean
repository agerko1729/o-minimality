module

public import PeriodCurveComparison.Equations
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Uniform closure of the algebra of rational functions on a compact set
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

namespace Runge
variable {T : Type} [TopologicalSpace T] [CompactSpace T] {s : Finset ℂ}
variable (X : C(T,ℂ))

/-- Restrictions of regular functions. The compact set is parametrized by X. -/
def restrictions (s : Finset ℂ) : Subalgebra ℂ C(T,ℂ) where
  carrier := {g | ∃ f, Regular s f ∧ ∀ i, g i = f (X i)}
  zero_mem' := ⟨_,Regular.const _ 0,fun _ => rfl⟩
  one_mem' := ⟨_,Regular.const _ 1,fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    exact ⟨_,ha.add hb,fun i => congrArg₂ (·+·) (ea i) (eb i)⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    exact ⟨_,ha.mul hb,fun i => congrArg₂ (·*·) (ea i) (eb i)⟩
  algebraMap_mem' c := ⟨_,Regular.const _ c,fun _ => rfl⟩

abbrev algebra (s : Finset ℂ) := (restrictions X s).topologicalClosure

instance (s : Finset ℂ) : CompleteSpace (algebra X s) :=
  @IsClosed.completeSpace_coe _ _ _ _ (restrictions X s).isClosed_topologicalClosure

def coord (s : Finset ℂ) : algebra X s :=
  ⟨X,(restrictions X s).le_topologicalClosure ⟨_,Regular.id _,fun _ => rfl⟩⟩

def good (s : Finset ℂ) : Set ℂ := {z | IsUnit (z • 1 - coord X s)}

theorem good_open : IsOpen (good X s) :=
  Units.isOpen.preimage (show Continuous (fun z : ℂ => z • 1 - coord X s) by fun_prop)

theorem good_iff (z : ℂ) : z ∈ good X s ↔ ∃ g : C(T,ℂ), g ∈ algebra X s ∧ ∀ i, (z-X i)*g i = 1 := by
  rw [good,mem_ofPred_eq,isUnit_iff_exists_inv]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,a.property,fun i => ?_⟩
    have e := congrArg (fun a : algebra X s => a.val i) ha
    change (z*1-X i)*a.val i = 1 at e
    simpa using e
  · rintro ⟨a,ha,he⟩
    refine ⟨⟨a,ha⟩,Subtype.ext (ContinuousMap.ext fun i => ?_)⟩
    change (z*1-X i)*a i = 1
    simpa using he i

def kernel (z : ℂ) (h : ∀ i, z ≠ X i) : C(T,ℂ) :=
  ⟨fun i => (z-X i)⁻¹,(continuous_const.sub X.continuous).inv₀ fun i => sub_ne_zero.mpr (h i)⟩

theorem kernel_iff (z : ℂ) (h : ∀ i, z ≠ X i) : z ∈ good X s ↔ kernel X z h ∈ algebra X s := by
  rw [good_iff]
  constructor
  · rintro ⟨g,hg,he⟩
    have eq : kernel X z h = g := ContinuousMap.ext fun i => inv_eq_of_mul_eq_one_right (he i)
    rwa [eq]
  · exact fun he => ⟨_,he,fun i => mul_inv_cancel₀ (sub_ne_zero.mpr (h i))⟩

theorem puncture {z : ℂ} (hz : z ∈ s) (h : ∀ i, z ≠ X i) : z ∈ good X s := by
  apply (kernel_iff X z h).mpr
  have hr : Regular s (fun w => z-w) :=
    ((Regular.const s z).add (Regular.id s).neg).congr fun _ _ => (sub_eq_add_neg ..).symm
  exact (restrictions X s).le_topologicalClosure
    ⟨_,hr.inv (fun w hw => sub_ne_zero.mpr fun e => hw (e ▸ hz)),fun _ => rfl⟩

end Runge

end SharpPeriods.CurveComparison
