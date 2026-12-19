module

public import PeriodCoherent.Common
public import PeriodCoherent.Bounds

@[expose] public section

/-!
# Finite generation for direct sums of twists on projective space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul Submodule

variable {ι A : Type*} [CommRing A] [LinearOrder ι] [Fintype ι] {j : ℕ} (d : Fin j → ℤ) (c : ℤ)

/-- An explicit denominator bound for representatives modulo exact cochains. -/
theorem twist_representative (t : ℕ) (ht : ∀ i, d i - c ≤ t)
    (v : Cochains (Free ι A j) (vars ι A)) (hv : v ∈ (twist ι A d).sections c)
    (hz : boundary _ (vars ι A) v = 0) :
    ∃ y ∈ (twist ι A d).sections c, ∃ x ∈ (twist ι A d).numerators c t,
      v - boundary _ (vars ι A) y = decode _ (vars ι A) t x := by
  obtain ⟨k,x,hx,he,hclosed⟩ := (twist ι A d).lift_cycle c hv hz
  obtain ⟨u,hu,hres⟩ := normalize k d c hx hclosed univ
  obtain ⟨w,hw,hwe⟩ := common_stage d c t ht k _
    (Submodule.sub_mem _ hx (differential_mem d c k hu)) hres
  refine ⟨_,(twist ι A d).decode_mem c hu,w,hw,?_⟩
  rw [hwe,map_sub,he,decode_commutes]

theorem twist_bounded : (twist ι A d).bounded c 0 := by
  obtain ⟨t,ht⟩ := uniform_nat (fun i => (d i - c).toNat)
  have he i : d i - c ≤ t := by have := ht i; omega
  let V := (twist ι A d).numerators c t
  have hV : V.FG := fg_pi (fun _ => fg_pi (fun _ => forms_fg _))
  let D := (decode (Free ι A j) (vars ι A) t).restrictScalars A
  refine ⟨V.map D,hV.map D,fun v hv _ hz => ?_⟩
  obtain ⟨y,hy,x,hx,he⟩ := twist_representative d c t he v hv hz
  exact ⟨y,hy,⟨x,hx,he.symm⟩⟩

end SharpPeriods.Coherent
