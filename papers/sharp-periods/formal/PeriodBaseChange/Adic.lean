module

public import PeriodBaseChange.Pull

@[expose] public section

/-!
# Pullback on the full adic completion and its differential
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBase

open Set Function
open scoped Classical

open DeRham Adic

namespace Lift

variable {K L : Type} [CommRing K] [CommRing L] {τ : K →+* L}
  {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
  (f : Lift τ A B) {I : Ideal A} {J : Ideal B} (h : I ≤ J.comap f.map) (n : ℕ)

include h in
theorem respects : Respects I J 0 (f.pull n) := by
  intro r
  have hp : I^r ≤ (J^r).comap f.map := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr h) r
  intro z hz
  refine Submodule.smul_induction_on hz (fun a ha w _ => ?_) (fun u v hu hv => ?_)
  · rw [f.pull_smul]
    exact Submodule.smul_mem_smul (show f.map a ∈ J^r from hp ha) Submodule.mem_top
  · rw [map_add]
    exact (power J _ r).add_mem hu hv

/-- The induced pullback on adically completed relative forms. -/
def forward : Completed K I n →+ Completed L J n := (f.respects h n).extend

variable {n}

theorem lifts {x : Completed K I n} {a : Omega K A n} {r : ℕ}
    (ha : Lifts I r x a) : Lifts J r (f.forward h n x) (f.pull n a) :=
  (f.respects h n).lifting ha

theorem differentiate (x : Completed K I n) :
    f.forward h (n+1) (DeRham.differentiate K I n x) = DeRham.differentiate L J n (f.forward h n x) := by
  refine Adic.ext (fun r => ?_)
  have hx := Adic.lifts I (r+1) x
  exact ⟨_,f.lifts h (d_lift hx),by rw [f.pull_d]; exact d_lift (f.lifts h hx)⟩

theorem scale (x : Completed K I n) (a : A) : f.forward h n (a • x) = f.map a • f.forward h n x := by
  refine Adic.ext (fun r => ?_)
  have hx := Adic.lifts I r x
  exact ⟨_,f.lifts h (hx.smul _),by rw [f.pull_smul]; exact (f.lifts h hx).smul _⟩

end Lift
end SharpPeriods.RelativeBase
