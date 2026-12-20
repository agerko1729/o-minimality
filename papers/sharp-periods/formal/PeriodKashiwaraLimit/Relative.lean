module

public import PeriodKashiwaraLimit.Opposition

@[expose] public section

/-!
# Induced Lefschetz bounds on all original weight layers
-/

noncomputable section

namespace SharpPeriods.KashiwaraLimit

open Set Function DeligneGeometry
open Deligne (Flags)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V]


variable {X : Flags V} {M : ℤ → Submodule ℂ V} {N : Module.End ℂ V}
open AdmissibleWeights (Chain)
open RelativeMonodromy (Relative)
variable {l : ℕ} {W : Fin (l+1) → Submodule ℂ V} {c : Fin l → ℤ}
  (t : Chain N W c) (m : Relative N W c M)

def Graded (X : Flags V) (W : Fin (l+1) → Submodule ℂ V) (M : ℤ → Submodule ℂ V) :=
  ∀ (i : Fin l) (k : ℤ),Opposed (flags X (W i.castSucc) (W i.succ)) (grade M (W i.castSucc) (W i.succ)) k

variable (i : Fin l)
include t m

theorem injective (r : ℕ) (k : ℤ) (e : c i+r≤k+1) : Reflects N (restrict M (W i.castSucc)) r k := by
  intro j hj x hx h
  refine ⟨hx.1,m.reflect t.first j r i.castSucc ?_ hx.1 hx.2 h.2⟩
  intro v hv
  have u := t.centers (Fin.succ_le_succ_iff.mp (hv.trans (Fin.castSucc_le_succ i)))
  omega

theorem surjective : Reaches N (grade M (W i.castSucc) (W i.succ)) (c i) := by
  intro r x hx
  obtain ⟨a,ha,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨b,hb,h⟩ := m.surjective i r y hy
  refine ⟨b,Submodule.mem_sup_right hb,?_⟩
  rw [grade,restrict,inf_comm,← sup_inf_assoc_of_le _ (t.weights (Fin.castSucc_le_succ i))]
  constructor
  · rw [show a+y-(N^r) b=a-((N^r) b-y) by abel]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ha) h
  exact (W _).sub_mem ((W _).add_mem (t.weights (Fin.castSucc_le_succ i) ha) hy.1) (stable (t.stable _) r hb.1)

theorem layer (f : Horizontal X N) (b : Graded X W M) (a : ∀ k,Opposed X (restrict M (W i.castSucc)) k) :
    Layer X M N (W i.castSucc) (W i.succ) (c i) :=
  ⟨t.weights (Fin.castSucc_le_succ i),m.monotone,m.first,m.last,m.move,f,
    t.stable _,t.stable _,a,b i,injective t m i,surjective t m i⟩


end SharpPeriods.KashiwaraLimit
