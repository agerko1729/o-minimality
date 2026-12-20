module

public import PeriodKashiwaraLimit.Relative

@[expose] public section

/-!
# The graded limit theorem on all partial sums of the weight filtration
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

variable (f : Horizontal X N) (b : Graded X W M)
include t m f b
theorem on_weight (j : Fin (l+1)) : ∀ k,Opposed X (restrict M (W j)) k := by
  induction j using Fin.induction with
  | zero =>
    intro k
    apply DeligneGeometry.empty
    simp [restrict,t.first]
  | succ i ih => exact (layer t m i f b ih).opposed

theorem complete : ∀ k,Opposed X M k := by
  have e : restrict M (W (Fin.last l))=M := funext fun i => by simp [restrict,t.last]
  rw [← e]
  exact on_weight t m f b _

theorem compatible (i : Fin l) (s : Bool) (p k : ℤ) :
    grade (X.flag s) (W i.castSucc) (W i.succ) p ⊓ grade M (W i.castSucc) (W i.succ) k=
      W i.castSucc ⊔ (X.flag s p ⊓ restrict M (W i.succ) k) :=
  (layer t m i f b (on_weight t m f b _)).intersection s p k


end SharpPeriods.KashiwaraLimit
