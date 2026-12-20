module

public import PeriodDeligneGeometry.Mixed
public import PeriodAdmissibleWeights

@[expose] public section

/-!
# Filtration shifts under the logarithm of monodromy
-/

noncomputable section

namespace SharpPeriods.KashiwaraLimit

open Set Function DeligneGeometry
open Deligne (Flags)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V]


variable {X : Flags V} {M : ℤ → Submodule ℂ V} {N : Module.End ℂ V}

def Shift (f : Module.End ℂ V) (B : ℤ → Submodule ℂ V) (t : ℤ) :=
  ∀ k,MapsTo f (B k) (B (k-t))

def Horizontal (X : Flags V) (N : Module.End ℂ V) := ∀ s,Shift N (X.flag s) 1

theorem Shift.pow {a : ℤ} (e : Shift N M a) (r : ℕ) : Shift (N^r) M (a*r) := by
  induction r with
  | zero => intro k x hx;simpa using hx
  | succ r ih =>
    intro k x hx
    rw [pow_succ',Module.End.mul_apply,Nat.cast_succ,mul_add,mul_one,sub_add_eq_sub_sub]
    exact e _ (ih k hx)

theorem Horizontal.pow (e : Horizontal X N) (s : Bool) (r : ℕ) :
    Shift (N^r) (X.flag s) r := by simpa only [one_mul] using (e s).pow r

def restrict (M : ℤ → Submodule ℂ V) (U : Submodule ℂ V) (k : ℤ) := U ⊓ M k

def grade (M : ℤ → Submodule ℂ V) (L U : Submodule ℂ V) (k : ℤ) := L ⊔ restrict M U k

def flags (X : Flags V) (L U : Submodule ℂ V) : Flags V :=
  ⟨fun s => grade (X.flag s) L U,fun s _ _ e => sup_le_sup_left (inf_le_inf_left _ (X.down s e)) _⟩

theorem Shift.restrict {a : ℤ} (e : Shift N M a) {U : Submodule ℂ V} (h : MapsTo N U U) :
    Shift N (restrict M U) a := fun k _ v => ⟨h v.1,e k v.2⟩

theorem Shift.grade {a : ℤ} (e : Shift N M a) {L U : Submodule ℂ V} (h : MapsTo N U U) (t : MapsTo N L L) :
    Shift N (grade M L U) a := by
  intro k v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.add_mem_sup (t hx) (e.restrict h k hy)

theorem Horizontal.flags (e : Horizontal X N) {L U : Submodule ℂ V} (h : MapsTo N U U) (t : MapsTo N L L) :
    Horizontal (flags X L U) N := fun s => (e s).grade h t


end SharpPeriods.KashiwaraLimit
