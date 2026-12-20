module

public import PeriodWeightRetractions.Parallel

@[expose] public section

/-!
# Preservation of a continuously generated subbundle is closed
-/

noncomputable section

namespace SharpPeriods.WeightRetractions

open Function Filter Set DeligneGeometry
open scoped Classical Topology
set_option autoImplicit false
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

variable {X : Type} [TopologicalSpace X] {r : ℕ} (A : X → Submodule ℂ (Hodge.Vec r))
open Module (finrank finBasis)
def extendable (x : X) : Submodule ℂ (Hodge.Vec r) where
  carrier := {v | ∃w : X → Hodge.Vec r,(∀y,w y∈A y) ∧ ContinuousAt w x ∧ w x=v}
  zero_mem' := ⟨fun _ => 0,fun y => (A y).zero_mem,continuousAt_const,rfl⟩
  add_mem' := by
    rintro _ _ ⟨w,s,a,rfl⟩ ⟨v,t,b,rfl⟩
    exact ⟨w+v,fun y => (A y).add_mem (s y) (t y),a.add b,rfl⟩
  smul_mem' := by
    rintro c _ ⟨w,s,a,rfl⟩
    exact ⟨c • w,fun y => (A y).smul_mem _ (s y),a.const_smul c,rfl⟩

structure Bundle : Prop where
  sections : ∀x,A x≤extendable A x
  rank : ∀x,∀ᶠy in 𝓝 x,finrank ℂ (A y)≤finrank ℂ (A x)

variable {A}
theorem Bundle.outside (t : Bundle A) {x : X} {w : X → Hodge.Vec r}
    (c : ContinuousAt w x) (h : w x∉A x) : ∀ᶠy in 𝓝 x,w y∉A y := by
  let n := finrank ℂ (A x)
  let v := finBasis ℂ (A x)
  choose F a b d using fun i => t.sections x (v i).prop
  let D (y) : Fin (n+1) → Hodge.Vec r := Fin.cons (w y) (fun i => F i y)
  have m : ContinuousAt D x := continuousAt_pi.mpr (Fin.cases c (fun j => b j))
  have p : LinearIndependent ℂ (D x) := by
    have e : (fun i => F i x)=(A x).subtype ∘ v := funext d
    have j : LinearIndependent ℂ (fun i => F i x) := e.symm ▸ v.linearIndependent.map' _ (A x).ker_subtype
    apply j.finCons
    exact fun u => h ((Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact a i x)) u)
  filter_upwards [t.rank x,m (isOpen_setOfPred_linearIndependent.mem_nhds p)] with y q g
  intro u
  have f : ∀i,D y i∈A y := Fin.cases u fun i => a i y
  let l (i) : A y := ⟨D y i,f i⟩
  have k : LinearIndependent ℂ l := LinearIndependent.of_comp (A y).subtype g
  have z := k.fintype_card_le_finrank
  rw [Fintype.card_fin] at z
  exact Nat.not_succ_le_self n (z.trans q)

theorem Bundle.closed (t : Bundle A) (f : Module.End ℂ (Hodge.Vec r)) :
    IsClosed {x | MapsTo f (A x) (A x)} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x h
  change ¬∀v∈A x,f v∈A x at h
  push Not at h
  obtain ⟨v,a,b⟩ := h
  obtain ⟨w,s,c,rfl⟩ := t.sections _ a
  exact (t.outside (f.continuous_of_finiteDimensional.continuousAt.comp c) b).mono fun y m e => m (e (s y))


end SharpPeriods.WeightRetractions
