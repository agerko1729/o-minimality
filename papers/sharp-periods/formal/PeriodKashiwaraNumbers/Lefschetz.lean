module

public import PeriodKashiwaraNumbers.Opposition

@[expose] public section

/-!
# Equality of Hodge ranks on opposite monodromy grades
-/

noncomputable section

namespace SharpPeriods.KashiwaraNumbers

open Set Function DeligneGeometry
open Deligne (Flags)
open scoped Classical
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V]
open KashiwaraLimit (Shift Horizontal grade restrict flags)
open Module (finrank)
variable [FiniteDimensional ℂ V]

variable {X : Flags V} {M : ℤ → Submodule ℂ V} {N : Module.End ℂ V}
variable (a : Monotone M)
variable {t : ℤ} (w : Shift N M 2) (f : Horizontal X N)
  (b : ∀ k,Opposed X M k)

def Lefschetz (N : Module.End ℂ V) (M : ℤ → Submodule ℂ V) (t : ℤ) :=
  KashiwaraLimit.Reaches N M t ∧ ∀ r:ℕ,∀ x∈M (t+r),(N^r) x∈M (t-r-1) → x∈M (t+r-1)

variable (g : Lefschetz N M t) (r : ℕ) (s : Bool) (p : ℤ)
include a w f b g
theorem reflection : value X M s (t+r) (p+r)=value X M s (t-r) p := by
  let A := X.flag s (p+r) ⊓ M (t+r)
  let B := X.flag s p ⊓ M (t-r)
  let q := (M (t-r-1)).mkQ
  let e := q.comp (N^r)
  have k : A⊓e.ker=X.flag s (p+r) ⊓ M (t+r-1) := by
    rw [show e.ker=(M (t-r-1)).comap (N^r) by rw [LinearMap.ker_comp,Submodule.ker_mkQ]]
    refine le_antisymm (fun _ hx => ⟨hx.1.1,g.2 r _ hx.1.2 hx.2⟩) ?_
    intro x hx
    refine ⟨⟨hx.1,a (by omega) hx.2⟩,?_⟩
    rw [show t-(r:ℤ)-1=t+r-1-2*r by omega]
    exact w.pow r _ hx.2
  have u : A.map e=B.map q := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      have v := f.pow s r _ hx.1
      have m := w.pow r _ hx.2
      rw [add_sub_cancel_right] at v
      rw [show t+(r:ℤ)-2*r=t-r by omega] at m
      exact ⟨_,⟨v,m⟩,rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := KashiwaraLimit.reach_grade b a w f r s p g.1 (k:=t-r) (by omega) hx
    rw [show t-(r:ℤ)+2*r=t+r by omega] at hy
    have v : x-(N^r) y∈q.ker := by rw [Submodule.ker_mkQ];exact he.2
    exact ⟨y,hy,by simpa [e] using (sub_eq_zero.mp (by rwa [LinearMap.mem_ker,map_sub] at v)).symm⟩
  change dim A-_=jump _ _ _
  rw [← k,← nullity,u]
  exact image_dim _ _ _ (a (by omega))


end SharpPeriods.KashiwaraNumbers
